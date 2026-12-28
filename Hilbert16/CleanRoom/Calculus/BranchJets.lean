import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.BroadTaylorFit
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.ChartGrowth
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarRay
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.HigherJetTargetTrials
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.LowerEndFromFloor
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.RepresentedJets
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.SolvedJets
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.RequestRooms.AngularRooms
/-! # Vertical jets of the old backgrounds on the graph of a smooth sheet

Over an explicit family of tests of the new chart take all points of all usable bands, and in each fibre all smooth
sheets whose value and vertical jets follow the Taylor polynomial of the branch. Along such a sheet the backgrounds of
the wide chart are read through one representative at the mark of the path, and their vertical jets follow the Taylor
polynomial of the reference backgrounds, with one bound and one common threshold. When the chart grows on its frame,
its own logarithm grows there with one constant.
Source: `04-calculus.tex:46–77,95–127,663–709,729–786,795–869,927–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

open private scalarTaylor_gap from Hilbert16.CleanRoom.Calculus.BroadTaylorFit
open private jet_abs from Hilbert16.CleanRoom.Calculus.BranchReads

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}

/-- The input over the free path of a test along its ordinary test and a sheet is the graph input of the sheet. -/
theorem pathInputAlong_graph {R : PacketRequest m n k b} (T : PacketTest F n b R) (φ : ℂ → ComplexSpace q) (w : ℂ) :
    pathInputAlong T.path (fun z => (Fin.append (T.ordinary.value z) (φ z) : ComplexSpace (n + q))) w =
      ordinaryGraphInput (T.input w) (φ w) := by
  funext l
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
      simp only [pathInputAlong, ordinaryGraphInput, PacketTest.input, Fin.append_left, Fin.append_right]
  · simp only [pathInputAlong, ordinaryGraphInput, PacketTest.input, Fin.append_right]

/-- The complex input of a real point of a free path. -/
theorem complexify_freePathInput {P : FreePath F} {x : ℝ → Space (n + q)} {u : ℝ} (late : P.start < u) :
    Blueprint.complexify (freePathInput P x u) =
      Fin.append (fun j => ((x u j : ℝ) : ℂ)) (fun j => Complex.exp (P.freeLog (u : ℂ) j)) := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · simp [Blueprint.complexify, freePathInput]
  · have im0 := P.freeLog_real u late l
    simp only [Blueprint.complexify, freePathInput, Fin.append_right]
    apply Complex.ext
    · simp
    · simp [Complex.exp_im, im0]

/-- The Taylor controlled vertical jets of the backgrounds of the wide chart along smooth sheets which follow the Taylor
polynomial of the branch, at the far points of the usable bands of an explicit family slow on its whole forward range, with
the consecutive floor after its common starts, over real points of `N`, the given lead past the cuts of the members, fixed
before the family, after the side weight, the joins, the orders and the backstep of the family.
Source: `04-calculus.tex:46–77,95–127,663–709,729–786,795–869,927–1004`. -/
def BranchJetsIn {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (power : ℝ)
    (Q : PacketRequest m (n + q) k (Fin.append b u)) (keep K : ℕ) (N : Set (Space n)) (side : ℝ) (jets : ℕ)
    (lead : ℝ) : Prop :=
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
        side ≤ R.minimumSideWeight → (∀ j, 4 * R.maximumJoinEpsilon j ≤ Q.maximumJoinEpsilon j) → jets ≤ R.jetOrder →
        jets ≤ R.taylorOrder → R.backstep < Q.backstep → A.InAngularRooms → (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep)) →
        Nonempty (OrdinaryTaylorControl A R.taylorOrder) → SlowForward A →
        (∀ i u, (A.test i).geometry.commonStart < u → (LeftSlack.consecutiveFloor m).Ready (A.test i).path u) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
        (∃ D : ℝ, 0 ≤ D ∧ ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → ∀ e, 0 < e → e ≤ K → ∀ l,
          ‖realJet e (fun w : ℝ => (A.test i).ordinary.value ((z.re : ℂ) + Complex.I * w) l) z.im -
            realJet e (realTaylor (higherOrder keep K) (fun t => ((A.test i).ordinary.real_reference t l : ℂ)) z.re)
              z.im‖ ≤ D * |z.im| ^ (higherPower keep K + 1)) →
        ∀ E : ℝ, 0 ≤ E → ∃ (far : RateThreshold m) (bound Kg : ℝ), CommonFar A far ∧ 0 < Kg ∧
          ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
            far.Ready (A.test i).path z.re → (A.test i).workingAnchor - R.backstep + lead ≤ z.re →
            BranchColumn W.chart room B N (A.test i) z.re →
            ∀ φ : ℂ → ComplexSpace q, ContDiffAt ℝ K (fun w : ℝ => φ ((z.re : ℂ) + Complex.I * w)) z.im →
            ‖φ z - branchTaylor B.value (A.test i) (higherOrder keep K + 2) z‖ ≤
              E * |z.im| ^ (higherOrder keep K + 3) →
            (∀ e, 0 < e → e ≤ K → ∀ l, ‖realJet e (fun w : ℝ => φ ((z.re : ℂ) + Complex.I * w) l) z.im -
              realJet e (fun w : ℝ => branchTaylor B.value (A.test i) (higherOrder keep K)
                ((z.re : ℂ) + Complex.I * w) l) z.im‖ ≤ E * |z.im| ^ (higherPower keep K + 1)) →
            (∀ r : RepresentativeAt (W.chart.logarithm sign j j) (mark (A.test i).path.freeLog sign j)
                (ordinaryGraphInput ((A.test i).input z) (φ z)),
              GrowthAt F ((W.chart.logarithm sign j j).value r.representative)
                (ordinaryGraphInput ((A.test i).input z) (φ z)) j Kg ((A.test i).path.referenceLog j z.re)) ∧
            (j.val = 0 → (∀ sign', mark (A.test i).path.freeLog sign' W.chart.firstBand =
                W.chart.realLift (realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re)
                  (B.value (packetRealSourcePath (A.test i) z.re)))) ∧
              (∀ l, ∃ r : (W.chart.background sign j l).Representative,
                (W.chart.background sign j l).tag r = mark (A.test i).path.freeLog sign j ∧
                Blueprint.complexify (realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re)
                  (B.value (packetRealSourcePath (A.test i) z.re))) ∈ (W.chart.background sign j l).domain r) ∧
              ∃ (P' : FreePath F) (D : BandDetermination P'), P'.freeLog = (A.test i).path.freeLog ∧
                ((z.re : ℝ) : ℂ) ∈ D.domain ∧
                (∀ l (r : (W.chart.background sign j l).Representative),
                  (W.chart.background sign j l).tag r = mark (A.test i).path.freeLog sign j →
                  Blueprint.complexify (realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re)
                  (B.value (packetRealSourcePath (A.test i) z.re))) ∈
                    (W.chart.background sign j l).domain r →
                  (W.chart.background sign j l).value r (Blueprint.complexify (realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re)
                  (B.value (packetRealSourcePath (A.test i) z.re)))) =
                    D.background ((z.re : ℝ) : ℂ) l) ∧
                ∀ l, ∃ r : (W.chart.logarithm sign j l).Representative,
                  (W.chart.logarithm sign j l).tag r = mark (A.test i).path.freeLog sign j ∧
                  Blueprint.complexify (realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re)
                  (B.value (packetRealSourcePath (A.test i) z.re))) ∈
                    (W.chart.logarithm sign j l).domain r ∧
                  (W.chart.logarithm sign j l).value r (Blueprint.complexify (realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re)
                  (B.value (packetRealSourcePath (A.test i) z.re)))) =
                    D.logarithm l ((z.re : ℝ) : ℂ)) ∧
            (∀ l, ∃ r : (W.chart.background sign j l).Representative,
              (W.chart.background sign j l).tag r = mark (A.test i).path.freeLog sign j ∧
              ordinaryGraphInput ((A.test i).input z) (φ z) ∈ (W.chart.background sign j l).domain r ∧
              ∀ p ≤ min K Q.taylorOrder,
                ‖realJet p (fun w : ℝ => (W.chart.background sign j l).value r
                    (ordinaryGraphInput ((A.test i).input ((z.re : ℂ) + Complex.I * w))
                      (φ ((z.re : ℂ) + Complex.I * w)))) z.im -
                  realJet p (realTaylor Q.taylorOrder (fun t => ((A.test i).path.referenceBackground t l : ℂ)) z.re)
                    z.im‖ ≤ bound * |z.im| ^ (Q.taylorOrder + 1 - p)) ∧
            ∃ (P' : FreePath F) (D : BandDetermination P'), P'.freeLog = (A.test i).path.freeLog ∧ z ∈ D.domain ∧
              (∀ l (r : (W.chart.background sign j l).Representative),
                (W.chart.background sign j l).tag r = mark (A.test i).path.freeLog sign j →
                ordinaryGraphInput ((A.test i).input z) (φ z) ∈ (W.chart.background sign j l).domain r →
                (W.chart.background sign j l).value r (ordinaryGraphInput ((A.test i).input z) (φ z)) =
                  D.background z l) ∧
              ∀ l, ∃ r : (W.chart.logarithm sign j l).Representative,
                (W.chart.logarithm sign j l).tag r = mark (A.test i).path.freeLog sign j ∧
                ordinaryGraphInput ((A.test i).input z) (φ z) ∈ (W.chart.logarithm sign j l).domain r ∧
                (W.chart.logarithm sign j l).value r (ordinaryGraphInput ((A.test i).input z) (φ z)) =
                  D.logarithm l z

/-- At a given side weight and lead of the service. The Taylor controlled vertical jets along smooth sheets from a service of one request in one neighbourhood, higher
jet trials over a room of the request, and the jets of the branch within a radius.
Source: `04-calculus.tex:46–77,95–127,663–709,729–786,795–869,927–1004`. -/
theorem exists_branchJets_led {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} {near roomC : Set (ComplexSpace (n + q))}
    {Q : PacketRequest m (n + q) k (Fin.append b u)} {jetsQ : ℕ}
    {sideQ leadQ : ℝ} (leadQ0 : 0 ≤ leadQ)
    (familiesQ : JointGrowth.ServesRequestAt W.chart mark order power near jetsQ Q sideQ leadQ) (taylorQ : Q.taylorOrder ≤ order)
    (inside : roomC ⊆ Q.ordinary.larger) {N₂ N₃ : Set (Space (n + q))}
    (trialsS : HigherJetTrials W.chart (near ∩ near) roomC N₂) (trialsG : HigherJetTrials W.chart near roomC N₃)
    {ρ : ℝ} (ρ0 : 0 < ρ) (ball₂ : ball (Fin.append b u) ρ ⊆ N₂ ∩ N₃) (keep K : ℕ) (orders : order ≤ keep + 1)
    {N₁ : Set (Space n)} {jets₂ : ℕ} (branch : X.square.BranchTestJetsIn room B (higherOrder keep K + 2) N₁ jets₂ ρ) :
    ∃ side : ℝ, BranchJetsIn X room B mark power Q keep K (N₁ ∩ ball b ρ) side
      (max (max (max jetsQ jets₂) (higherOrder keep K + 2)) jetsQ) (max (max leadQ leadQ) leadQ + 6) := by
  classical
  have solved := JointGrowth.ServesRequestAt.solvedJets_at leadQ0 familiesQ taylorQ inside trialsS
  have growing := FrameGrowthLed.targetGrowth_at leadQ0 (JointGrowth.ServesRequestAt.frameGrowthLed familiesQ) inside
    trialsG
  have region : farFree F X.level ⊆ X.square.context.freeDomain := by rw [X.context]; exact subset_rfl
  set J := higherOrder keep K with hJ
  refine ⟨max (max sideQ sideQ) sideQ, ?_⟩
  intro R ι A weight joins jet taylor back angular tuned explicit control slowA floor inner less powers ordinaryJets E E0
  obtain ⟨control⟩ := control
  obtain ⟨μ, slowBound⟩ := slowA
  obtain ⟨D₀, D₀0, ordJets⟩ := ordinaryJets
  have jetsOf {x : ℕ} (h : max (max (max jetsQ jets₂) (J + 2)) jetsQ ≤ x) :
      jetsQ ≤ x ∧ jets₂ ≤ x ∧ J + 2 ≤ x ∧ jetsQ ≤ x :=
    ⟨(((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans h,
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans h,
      ((le_max_right _ _).trans (le_max_left _ _)).trans h, (le_max_right _ _).trans h⟩
  obtain ⟨K₁, farB, K0, commonB, estimate⟩ := branch A (jetsOf jet).2.1 (jetsOf taylor).2.1 tuned
  obtain ⟨farR, commonR, rays⟩ := controlledFamily_farRay anchors.flag_saturated A tuned W.level_nonneg
  let c₀ := A.commonBound
  have c₀0 : 0 < c₀ := A.commonBound_positive
  let M₁ : ℝ := c₀ + K₁ * (c₀ + 1)
  have M₁0 : 0 < M₁ := by positivity
  let D₁ : ℝ := control.constant + control.constant * ((R.taylorOrder + 1 - (J + 3) : ℕ) : ℝ)
  have cc := control.constant_positive
  have D₁0 : 0 ≤ D₁ := by positivity
  let Eall : ℝ := max (max E D₁) D₀
  have Eall0 : 0 ≤ Eall := (E0.trans (le_max_left _ _)).trans (le_max_left _ _)
  obtain ⟨least₁, least₁0, make⟩ := solved keep K orders M₁ Eall M₁0 Eall0
  obtain ⟨leastG, leastG0, makeG⟩ := growing keep K orders M₁ Eall M₁0 Eall0
  let least := min least₁ leastG
  have least0 : 0 < least := lt_min least₁0 leastG0
  have shrink : Tendsto (fun t : ℝ => c₀ ^ 2 * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (c₀ ^ 2)
  obtain ⟨U, low⟩ := eventually_atTop.mp (shrink.eventually (eventually_le_nhds (lt_min one_pos least0)))
  obtain ⟨farU, commonU, late⟩ := exists_commonFar_clock A U
  let far₀ : RateThreshold m := ⟨farB.comparisons ++ (farR.comparisons ++ farU.comparisons)⟩
  have common₀ : CommonFar A far₀ := commonB.append (commonR.append commonU)
  -- the points with every lower end past the cut and before the point from which the free path is far out
  let κ := {p : ι × Bool × Fin m × ℂ × (ℂ → ComplexSpace q) × ℝ //
    p.2.2.2.1 ∈ usablePacketBand (A.test p.1) p.2.1 p.2.2.1 ∧
    0 < signedHeight p.2.1 p.2.2.2.1 ∧ far₀.Ready (A.test p.1).path p.2.2.2.1.re ∧
    BranchColumn W.chart room B (N₁ ∩ ball b ρ) (A.test p.1) p.2.2.2.1.re ∧
    ContDiffAt ℝ K (fun w : ℝ => p.2.2.2.2.1 ((p.2.2.2.1.re : ℂ) + Complex.I * w)) p.2.2.2.1.im ∧
    ‖p.2.2.2.2.1 p.2.2.2.1 - branchTaylor B.value (A.test p.1) (J + 2) p.2.2.2.1‖ ≤ E * |p.2.2.2.1.im| ^ (J + 3) ∧
    (∀ e, 0 < e → e ≤ K → ∀ l, ‖realJet e (fun w : ℝ => p.2.2.2.2.1 ((p.2.2.2.1.re : ℂ) + Complex.I * w) l)
      p.2.2.2.1.im - realJet e (fun w : ℝ => branchTaylor B.value (A.test p.1) J
        ((p.2.2.2.1.re : ℂ) + Complex.I * w) l) p.2.2.2.1.im‖ ≤ E * |p.2.2.2.1.im| ^ (higherPower keep K + 1)) ∧
    (A.test p.1).workingAnchor - R.backstep < p.2.2.2.2.2 ∧ p.2.2.2.2.2 < p.2.2.2.1.re ∧
    ∀ t, p.2.2.2.2.2 < t → pathFreePoint (A.test p.1).path t ∈ farFree F W.level}
  let member (a : κ) : ι := a.1.1
  let point (a : κ) : ℂ := a.1.2.2.2.1
  let state (a : κ) : ComplexSpace q := a.1.2.2.2.2.1 a.1.2.2.2.1
  let T (a : κ) := A.test (member a)
  have usable (a : κ) : point a ∈ usablePacketBand (T a) a.1.2.1 a.1.2.2.1 := a.2.1
  have column (a : κ) : BranchColumn W.chart room B (N₁ ∩ ball b ρ) (T a) (point a).re := a.2.2.2.2.1
  have cut (a : κ) : (T a).workingAnchor - R.backstep < (point a).re := (T a).cut_lt_re_of_mem_room (usable a).1
  have readyB (a : κ) : farB.Ready (T a).path (point a).re := fun e he => a.2.2.2.1 e (List.mem_append_left _ he)
  have readyR (a : κ) : farR.Ready (T a).path (point a).re := fun e he =>
    a.2.2.2.1 e (List.mem_append_right _ (List.mem_append_left _ he))
  have readyU (a : κ) : farU.Ready (T a).path (point a).re := fun e he =>
    a.2.2.2.1 e (List.mem_append_right _ (List.mem_append_right _ he))
  have height (a : κ) : |(point a).im| ≤ c₀ ^ 2 * Real.exp (-(point a).re) := roomHeight_le A (usable a).1
  have small (a : κ) : |(point a).im| ≤ min 1 least := (height a).trans (low _ (late _ _ (cut a) (readyU a)))
  have dom (a : κ) : (((point a).re : ℝ) : ℂ) ∈ (T a).ordinary.domain := PacketTest.real_mem_domain _ (cut a)
  have branchAt (a : κ) := estimate (member a) (point a).re (cut a) (readyB a) (column a).near.1 (column a).source
  have ordinaryJet (a : κ) (l : Fin n) (e : ℕ) (high : e ≤ J + 2) :
      ‖realJet e (fun s => ((T a).ordinary.real_reference s l : ℂ)) (point a).re‖ ≤ c₀ :=
    A.ordinary_jet_bound (member a) l e (high.trans (jetsOf jet).2.2.1) _ (dom a) (cut a).le
  let lower (a : κ) : ℝ := a.1.2.2.2.2.2
  have after (a : κ) : (T a).workingAnchor - R.backstep ≤ lower a := a.2.2.2.2.2.2.2.2.1.le
  have before (a : κ) : lower a < (point a).re := a.2.2.2.2.2.2.2.2.2.1
  have ray (a : κ) (t : ℝ) (ht : lower a < t) : pathFreePoint (T a).path t ∈ farFree F W.level :=
    a.2.2.2.2.2.2.2.2.2.2 t ht
  have positive : 0 < m := by
    have := X.square.context.firstBand.isLt
    omega
  have pathAnalytic (a : κ) : AnalyticAt ℝ (packetRealSourcePath (T a)) (point a).re :=
    realTestPath_analyticAt_backstep (T a) ⟨0, positive⟩ rfl (cut a)
  let curve (a : κ) (s : ℝ) : Space (n + q) :=
    Fin.append ((T a).ordinary.real_reference s) (B.value (packetRealSourcePath (T a) s))
  have curveJet (a : κ) {η : ℝ} (nonneg : 0 ≤ η)
      (ordinary : ∀ l e, 1 ≤ e → e ≤ J + 2 →
        ‖realJet e (fun s => ((T a).ordinary.real_reference s l : ℂ)) (point a).re‖ ≤ η) (e : ℕ) (low : 0 < e)
      (high : e ≤ J + 2) (j : Fin (n + q)) :
      |iteratedDeriv e (fun s => curve a s j) (point a).re| ≤ η + K₁ * (η + Real.exp (-Real.exp (point a).re)) := by
    have rest : 0 ≤ K₁ * (η + Real.exp (-Real.exp (point a).re)) := by positivity
    rw [← jet_abs]
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa only [curve, Fin.append_left] using (ordinary l e low high).trans (le_add_of_nonneg_right rest)
    · simpa only [curve, Fin.append_right] using
        ((branchAt a).2 η nonneg ordinary e low high l).trans (le_add_of_nonneg_left nonneg)
  have valueIn (a : κ) : curve a (point a).re ∈ N₂ ∩ N₃ := by
    refine ball₂ (mem_ball_iff_norm.mpr ((pi_norm_lt_iff ρ0).mpr fun j => ?_))
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa only [Pi.sub_apply, curve, Fin.append_left] using
        (norm_le_pi_norm _ l).trans_lt (mem_ball_iff_norm.mp (column a).near.2)
    · simpa only [Pi.sub_apply, curve, Fin.append_right] using (norm_le_pi_norm _ l).trans_lt (branchAt a).1
  let data : TargetData W.chart order J M₁ Eall N₂ A κ := {
    member := member
    sign := fun a => a.1.2.1
    band := fun a => a.1.2.2.1
    point := point
    curve := curve
    target := fun a => Fin.append ((T a).ordinary.value (point a)) (state a)
    lower := lower
    usable := usable
    upward := fun a => a.2.2.1
    before := before
    after := after
    ray := fun a t ht => W.region (ray a t ht)
    smooth := fun a => by
      refine contDiffAt_pi.mpr fun j => ?_
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · have h := (analyticAt_pi_iff.mp (pathAnalytic a)) (Fin.castAdd k l)
        simp only [packetRealSourcePath, Fin.append_left] at h
        simpa only [curve, Fin.append_left] using h.contDiffAt
      · have h := (analyticAt_pi_iff.mp ((B.analytic _ (column a).source).comp (pathAnalytic a))) l
        simpa only [curve, Fin.append_right, Function.comp_apply] using h.contDiffAt
    value := fun a => (valueIn a).1
    jets := fun a e low high j => by
      refine (curveJet a c₀0.le (fun l e _ high => ordinaryJet a l e high) e low high j).trans ?_
      have clock : Real.exp (-Real.exp (point a).re) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le)
      dsimp only [M₁]
      gcongr
    error := fun a j => by
      have unit : |(point a).im| ≤ 1 := (small a).trans (min_le_left _ _)
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · simp only [curve, Fin.append_left]
        have own : ((point a).re : ℂ) + Complex.I * ((point a).im : ℂ) = point a := by
          rw [mul_comm]; exact Complex.re_add_im _
        have h := control.comparison (member a) a.1.2.1 a.1.2.2.1 l (point a).re (point a).im
          (by rw [own]; exact (usable a).1) (cut a).le
        rw [own] at h
        have gap := scalarTaylor_gap (fun s => ((T a).ordinary.real_reference s l : ℂ)) (point a).re (point a).im
          control.constant (lo := J + 3) (hi := R.taylorOrder + 1) (by omega)
          (by have := (jetsOf taylor).2.2.1; omega) unit cc.le (fun e he => by
            obtain ⟨_, he⟩ := Finset.mem_Ico.mp he
            exact control.real_jet_bound (member a) l e (by omega) _ (dom a) (cut a).le)
        rw [Nat.add_sub_cancel, show J + 3 - 1 = J + 2 from rfl] at gap
        have order : |(point a).im| ^ (R.taylorOrder + 1) ≤ |(point a).im| ^ (J + 3) :=
          pow_le_pow_of_le_one (abs_nonneg _) unit (by have := (jetsOf taylor).2.2.1; omega)
        have total := norm_add_le _ _ |>.trans (add_le_add h gap)
        rw [sub_add_sub_cancel] at total
        refine total.trans ?_
        calc
          _ ≤ control.constant * |(point a).im| ^ (J + 3) +
              control.constant * ((R.taylorOrder + 1 - (J + 3) : ℕ) : ℝ) * |(point a).im| ^ (J + 3) := by gcongr
          _ = D₁ * |(point a).im| ^ (J + 3) := by dsimp only [D₁]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)
      · simp only [curve, Fin.append_right]
        have h := (norm_le_pi_norm _ l).trans a.2.2.2.2.2.2.1
        exact h.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
    background := fun a l e _ => by
      have germ : (fun s => (W.chart.realBackgroundFunction (freePathInput (T a).path (curve a) s) l : ℂ)) =ᶠ[𝓝 (point a).re]
          fun s => ((T a).path.referenceBackground s l : ℂ) := by
        filter_upwards [(column a).frame] with s hs
        rw [hs]
        exact congrArg (fun x => (W.chart.realBackgroundFunction x l : ℂ))
          (freePathInput_graph (T a).path (T a).ordinary.real_reference B.value s)
      simpa only [realJet, ← iteratedDeriv_eq_iterate] using germ.iteratedDeriv_eq e }
  -- the heights and the jets of the curves are at most one modulus at every point
  have slow : data.SlowAll := by
    have clock : Tendsto (fun t : ℝ => Real.exp (-Real.exp t)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp Real.tendsto_exp_atTop
    refine ⟨{
      value := fun t => c₀ ^ 2 * Real.exp (-t) + (μ.value t + K₁ * (μ.value t + Real.exp (-Real.exp t)))
      nonnegative := fun t => add_nonneg (by positivity) (add_nonneg (μ.nonnegative t)
        (mul_nonneg K0.le (add_nonneg (μ.nonnegative t) (Real.exp_pos _).le)))
      tends_zero := by
        simpa using shrink.add (μ.tends_zero.add ((μ.tends_zero.add clock).const_mul K₁)) }, fun a => ⟨?_, ?_⟩⟩
    · exact (height a).trans (le_add_of_nonneg_right (add_nonneg (μ.nonnegative _)
        (mul_nonneg K0.le (add_nonneg (μ.nonnegative _) (Real.exp_pos _).le))))
    · intro e low high j
      exact (curveJet a (μ.nonnegative _) (fun l e low high =>
        slowBound (member a) l e low (high.trans (jetsOf taylor).2.2.1) _ (cut a).le) e low high j).trans
          (le_add_of_nonneg_left (by positivity))
  obtain ⟨far₁, bound, common₁, read⟩ := make A ((le_max_left _ _).trans weight) joins (jetsOf jet).1
    (jetsOf taylor).1 back angular explicit
    inner less powers κ data slow (fun a => ((small a).trans (min_le_right _ _)).trans (min_le_left _ _))
    (fun a w => Fin.append ((T a).ordinary.value w) (a.1.2.2.2.2.1 w))
    (fun a => by
      have inOrd : (point a) ∈ (T a).ordinary.domain := ((T a).room_ordinary_range (usable a).1).1
      have own : (((point a).re : ℂ) + Complex.I * ((point a).im : ℂ)) = point a := by
        rw [mul_comm]; exact Complex.re_add_im _
      have analytic : AnalyticAt ℂ (T a).ordinary.value (((point a).re : ℂ) + Complex.I * ((point a).im : ℂ)) := by
        rw [own]; exact (T a).ordinary.holomorphic _ inOrd
      exact contDiffAt_finAppend (contDiffAt_vertical_of_analyticAt_pi _ analytic) a.2.2.2.2.2.1)
    (fun a => rfl)
    (fun a e e0 eK j => by
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · simp only [Fin.append_left]
        have hc : (fun t => ((data.curve a t (Fin.castAdd q l) : ℝ) : ℂ)) =
            fun t => ((T a).ordinary.real_reference t l : ℂ) := by
          funext t
          simp only [data, curve, Fin.append_left]
        rw [hc]
        refine (ordJets (member a) a.1.2.1 a.1.2.2.1 (point a) (usable a) e e0 eK l).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · simp only [Fin.append_right]
        have h := a.2.2.2.2.2.2.2.1 e e0 eK l
        have same : (fun w : ℝ => branchTaylor B.value (T a) J (((point a).re : ℂ) + Complex.I * w) l) =
            realTaylor J (fun t => (curve a t (Fin.natAdd n l) : ℂ)) (point a).re := by
          funext w
          simp [branchTaylor, curve, packetRealSourcePath]
        rw [same] at h
        exact h.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)))
  let dataG : TargetData W.chart order J M₁ Eall N₃ A κ := { data with value := fun a => (valueIn a).2 }
  have slowG : dataG.SlowAll := slow
  obtain ⟨farG, Kg, commonG, Kg0, growAt⟩ := makeG A ((le_max_right _ _).trans weight) joins (jetsOf jet).2.2.2
    (jetsOf taylor).2.2.2 back angular explicit inner less powers κ dataG slowG
    (fun a => ((small a).trans (min_le_right _ _)).trans (min_le_right _ _))
    (fun a k j => realJet k (fun w : ℝ => Fin.append ((T a).ordinary.value (((point a).re : ℂ) + Complex.I * w))
      (a.1.2.2.2.2.1 (((point a).re : ℂ) + Complex.I * w)) j) (point a).im)
    (fun a e e0 eK j => by
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · simp only [Fin.append_left]
        have hc : (fun t => ((dataG.curve a t (Fin.castAdd q l) : ℝ) : ℂ)) =
            fun t => ((T a).ordinary.real_reference t l : ℂ) := by
          funext t
          simp only [dataG, data, curve, Fin.append_left]
        rw [hc]
        refine (ordJets (member a) a.1.2.1 a.1.2.2.1 (point a) (usable a) e e0 eK l).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · simp only [Fin.append_right]
        have h := a.2.2.2.2.2.2.2.1 e e0 eK l
        have same : (fun w : ℝ => branchTaylor B.value (T a) J (((point a).re : ℂ) + Complex.I * w) l) =
            realTaylor J (fun t => (curve a t (Fin.natAdd n l) : ℂ)) (point a).re := by
          funext w
          simp [branchTaylor, curve, packetRealSourcePath]
        rw [same] at h
        exact h.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)))
  -- a lower end for each point, past the cut, where both reading thresholds are ready, a lead before the point
  obtain ⟨H, commonH, lowerOf⟩ :=
    exists_lowerEnds_from_cut anchors.flag_saturated A tuned floor W.level_nonneg (common₁.append commonG)
      (lead := max (max leadQ leadQ) leadQ) (le_max_of_le_left (le_max_of_le_left leadQ0))
  refine ⟨⟨far₀.comparisons ++ (far₁.comparisons ++ (farG.comparisons ++ H.comparisons))⟩, bound, Kg,
    common₀.append (common₁.append (commonG.append commonH)), Kg0, ?_⟩
  intro i sign j z hz upward ready farther column φ smoothφ valueφ jetsφ
  have ready₀ : far₀.Ready (A.test i).path z.re := fun x hx => ready x (List.mem_append_left _ hx)
  have ready₁ : far₁.Ready (A.test i).path z.re := fun x hx =>
    ready x (List.mem_append_right _ (List.mem_append_left _ hx))
  have readyG : farG.Ready (A.test i).path z.re := fun x hx =>
    ready x (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx)))
  have readyH : H.Ready (A.test i).path z.re := fun x hx =>
    ready x (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hx)))
  obtain ⟨lowerZ, cutL, startL, freeL, beforeL⟩ := lowerOf i z.re readyH farther
  have readyL₁ : far₁.Ready (A.test i).path lowerZ := fun x hx => startL x (List.mem_append_left _ hx)
  have readyLG : farG.Ready (A.test i).path lowerZ := fun x hx => startL x (List.mem_append_right _ hx)
  have leadS_le := le_max_left (max leadQ leadQ) leadQ
  have leadG_le := le_max_right (max leadQ leadQ) leadQ
  let a : κ := ⟨(i, sign, j, z, φ, lowerZ), hz, upward, ready₀, column, smoothφ, valueφ, jetsφ, cutL,
    by linarith, fun t ht => freeL t (by linarith)⟩
  refine ⟨?_, ?_⟩
  · have along : ∀ w, pathInputAlong (A.test i).path (fun w => Fin.append ((A.test i).ordinary.value w) (φ w)) w =
        ordinaryGraphInput ((A.test i).input w) (φ w) := pathInputAlong_graph (A.test i) φ
    rw [← along z]
    exact growAt a readyG cutL readyLG (show lowerZ + leadQ < z.re by linarith)
  obtain ⟨colPart, rest, logPart⟩ := read a ready₁ cutL readyL₁ (show lowerZ + (max leadQ leadQ) < z.re by linarith)
  refine ⟨fun zero => ?_, fun l => ?_, ?_⟩
  · obtain ⟨marks, reps, P', D, free', dom', bgv, logv⟩ := colPart zero
    have late : (A.test i).path.start < z.re :=
      (A.test i).path_backstep.trans_lt ((A.test i).cut_lt_re_of_mem_room hz.1)
    have graph := freePathInput_graph (A.test i).path (A.test i).ordinary.real_reference B.value z.re
    have e : Blueprint.complexify (realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re)
        (B.value (packetRealSourcePath (A.test i) z.re))) =
        Fin.append (fun j => ((curve a z.re j : ℝ) : ℂ)) (fun j => Complex.exp ((A.test i).path.freeLog (z.re : ℂ) j)) := by
      rw [← complexify_freePathInput late]
      exact congrArg Blueprint.complexify graph.symm
    refine ⟨fun sign' => (marks sign').trans (congrArg W.chart.realLift graph), fun l => ?_, P', D, free', dom',
      fun l r tag mem => ?_, fun l => ?_⟩
    · obtain ⟨r, tag, mem⟩ := reps l
      refine ⟨r, tag, ?_⟩
      rw [e]
      exact mem
    · rw [e] at mem ⊢
      exact bgv l r tag mem
    · obtain ⟨r, tag, mem, val⟩ := logv l
      refine ⟨r, tag, ?_, ?_⟩
      · rw [e]
        exact mem
      · rw [e]
        exact val
  rotate_left
  · have along : ∀ w, pathInputAlong (A.test i).path (fun w => Fin.append ((A.test i).ordinary.value w) (φ w)) w =
        ordinaryGraphInput ((A.test i).input w) (φ w) := pathInputAlong_graph (A.test i) φ
    obtain ⟨P', D, free', inD, bgEq, logEq⟩ := logPart
    refine ⟨P', D, free', inD, fun l r tag mem => ?_, fun l => ?_⟩
    · have mem' : pathInputAlong (A.test i).path (fun w => Fin.append ((A.test i).ordinary.value w) (φ w)) z ∈
          (W.chart.background sign j l).domain r := by
        rw [along]
        exact mem
      have h := bgEq l r tag mem'
      change (W.chart.background sign j l).value r
        (pathInputAlong (A.test i).path (fun w => Fin.append ((A.test i).ordinary.value w) (φ w)) z) = _ at h
      rw [along] at h
      exact h
    · obtain ⟨r, tag, mem, val⟩ := logEq l
      refine ⟨r, tag, ?_, ?_⟩
      · change pathInputAlong (A.test i).path (fun w => Fin.append ((A.test i).ordinary.value w) (φ w)) z ∈ _ at mem
        rw [along] at mem
        exact mem
      · change (W.chart.logarithm sign j l).value r
          (pathInputAlong (A.test i).path (fun w => Fin.append ((A.test i).ordinary.value w) (φ w)) z) = _ at val
        rw [along] at val
        exact val
  obtain ⟨r, tag, mem, bnd⟩ := rest l
  have along : ∀ w, pathInputAlong (A.test i).path (fun w => Fin.append ((A.test i).ordinary.value w) (φ w)) w =
      ordinaryGraphInput ((A.test i).input w) (φ w) := pathInputAlong_graph (A.test i) φ
  refine ⟨r, tag, ?_, fun p hp => ?_⟩
  · have h := mem
    change pathInputAlong (A.test i).path (fun w => Fin.append ((A.test i).ordinary.value w) (φ w)) z ∈ _ at h
    rwa [along] at h
  · have h := bnd p hp
    change ‖realJet p (fun w : ℝ => (W.chart.background sign j l).value r
      (pathInputAlong (A.test i).path (fun w => Fin.append ((A.test i).ordinary.value w) (φ w))
        ((z.re : ℂ) + Complex.I * w))) z.im - _‖ ≤ _ at h
    simp only [along] at h
    exact h

/-- The Taylor controlled vertical jets along smooth sheets from a service of one request in one neighbourhood, higher
jet trials over a room of the request, and the jets of the branch within a radius.
Source: `04-calculus.tex:46–77,95–127,663–709,729–786,795–869,927–1004`. -/
theorem exists_branchJets_at {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} {near roomC : Set (ComplexSpace (n + q))}
    {Q : PacketRequest m (n + q) k (Fin.append b u)} {jetsQ : ℕ}
    (serveQ : JointGrowth.ServesRequestWith W.chart mark order power near jetsQ Q) (taylorQ : Q.taylorOrder ≤ order)
    (inside : roomC ⊆ Q.ordinary.larger) {N₂ N₃ : Set (Space (n + q))}
    (trialsS : HigherJetTrials W.chart (near ∩ near) roomC N₂) (trialsG : HigherJetTrials W.chart near roomC N₃)
    {ρ : ℝ} (ρ0 : 0 < ρ) (ball₂ : ball (Fin.append b u) ρ ⊆ N₂ ∩ N₃) (keep K : ℕ) (orders : order ≤ keep + 1)
    {N₁ : Set (Space n)} {jets₂ : ℕ} (branch : X.square.BranchTestJetsIn room B (higherOrder keep K + 2) N₁ jets₂ ρ) :
    ∃ side lead : ℝ, 0 ≤ lead ∧ BranchJetsIn X room B mark power Q keep K (N₁ ∩ ball b ρ) side
      (max (max (max jetsQ jets₂) (higherOrder keep K + 2)) jetsQ) lead := by
  obtain ⟨sideQ, leadQ, leadQ0, familiesQ⟩ := serveQ
  obtain ⟨side, h⟩ := exists_branchJets_led X anchors room B leadQ0 familiesQ taylorQ inside trialsS trialsG ρ0 ball₂
    keep K orders branch
  exact ⟨side, _, by linarith [le_max_right (max leadQ leadQ) leadQ], h⟩

/-- Along smooth sheets which follow the Taylor polynomial of the branch with their vertical jets, the backgrounds of
the wide chart have Taylor controlled vertical jets at all far points of the usable bands of an explicit family, with
one bound, and with one lead for every request of the class of a request with angles at most its own.
Source: `03-separation.tex:191–204`; `04-calculus.tex:46–77,95–127,663–709,729–786,795–869,927–1004`. -/
theorem exists_branchJets {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    (Q₀ : PacketRequest m (n + q) k (Fin.append b u)) (serve : ServesFrameAt W.chart mark order power Q₀)
    (taylorQ : Q₀.taylorOrder ≤ order) (keep K : ℕ) (orders : order ≤ keep + 1) :
    ∃ lead : ℝ, 0 ≤ lead ∧ ∀ Q : PacketRequest m (n + q) k (Fin.append b u), Q₀.SameBeforeCeiling Q →
      (∀ j, Q.maximumJoinEpsilon j ≤ Q₀.maximumJoinEpsilon j) →
    ∃ (N : Set (Space n)) (side : ℝ) (jets : ℕ), IsOpen N ∧ b ∈ N ∧
      BranchJetsIn X room B mark power Q keep K N side jets lead := by
  classical
  obtain ⟨leadQ, leadQ0, serveAt⟩ := serve
  refine ⟨max (max leadQ leadQ) leadQ + 6, by linarith [le_max_right (max leadQ leadQ) leadQ],
    fun Q same below => ?_⟩
  obtain ⟨near, sideQ, jets₀, opened, inNear, families⟩ := serveAt Q same below
  have starts : JointGrowth.ServesStartsAt W.chart mark order power near jets₀ Q sideQ leadQ := families
  have taylor : Q.taylorOrder ≤ order := by rw [same.taylorOrder]; exact taylorQ
  have germIn := Q.ordinary.closure_inside (subset_closure Q.ordinary.contains_germ)
  obtain ⟨N₂, openN₂, inN₂, trialsS⟩ := exists_higherJetTargetTrials W.chart (opened.inter opened) ⟨inNear, inNear⟩
    Q.ordinary.larger_open germIn
  obtain ⟨N₃, openN₃, inN₃, trialsG⟩ := exists_higherJetTargetTrials W.chart opened inNear Q.ordinary.larger_open germIn
  obtain ⟨ρ, ρ0, ball₂⟩ := Metric.isOpen_iff.mp (openN₂.inter openN₃) _ ⟨inN₂, inN₃⟩
  have region : farFree F X.level ⊆ X.square.context.freeDomain := by rw [X.context]; exact subset_rfl
  obtain ⟨N₁, jets₂, openN₁, inN₁, branch⟩ := X.square.branchTestJets X.reads anchors X.level_nonneg region room B
    (higherOrder keep K + 2) ρ0
  obtain ⟨side, h⟩ := exists_branchJets_led X anchors room B leadQ0 starts.requestAt taylor subset_rfl trialsS trialsG
    ρ0 ball₂ keep K orders branch
  exact ⟨N₁ ∩ ball b ρ, side, _, openN₁.inter isOpen_ball, ⟨inN₁, mem_ball_self ρ0⟩, h⟩

/-- Over a square read in one room up to each order and a chart which serves every request in one neighbourhood with the
starts of the trials and one lead per class, the backgrounds of the wide chart have Taylor controlled vertical jets
along smooth sheets, for each bound of the orders, in one neighbourhood for every higher order up to the bound and every
request whose ordinary room contains a fixed room, with one lead for every request of its class with angles at most its
own. Source: `03-separation.tex:191–204`; `04-calculus.tex:46–77,95–127,663–709,729–786,795–869,927–1004`. -/
theorem exists_roomBranchJets {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (oneRoom : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem) {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    {near₀ : Set (ComplexSpace (n + q))} {floor : Fin m → ℝ}
    (floorServes : ∀ T : ℕ, ∃ jets : ℕ, ∀ Wf : PacketRequest m (n + q) k (Fin.append b u), Wf.jetOrder ≤ T →
      Wf.taylorOrder ≤ T → (∀ j, Wf.maximumJoinEpsilon j ≤ floor j) →
      JointGrowth.ServesStartsLed W.chart mark order power near₀ jets Wf)
    (opened₀ : IsOpen near₀) (inside₀ : complexify (Fin.append b u) ∈ near₀) {roomC : Set (ComplexSpace (n + q))}
    (openRoom : IsOpen roomC) (inRoom : complexify (Fin.append b u) ∈ roomC) :
    ∀ T : ℕ, ∃ V : Set (Space n), IsOpen V ∧ b ∈ V ∧ ∀ {order' : ℕ}, order ≤ order' → ∀ keep K : ℕ, order' ≤ keep + 1 →
      higherOrder keep K + 2 ≤ T → ∃ jets : ℕ, ∀ Q₀ : PacketRequest m (n + q) k (Fin.append b u),
      roomC ⊆ Q₀.ordinary.larger → Q₀.jetOrder ≤ order' →
      (∀ j, Q₀.maximumJoinEpsilon j ≤ floor j) → Q₀.taylorOrder ≤ order' →
      ∃ lead : ℝ, 0 ≤ lead ∧ ∀ Q : PacketRequest m (n + q) k (Fin.append b u), Q₀.SameBeforeCeiling Q →
        (∀ j, Q.maximumJoinEpsilon j ≤ Q₀.maximumJoinEpsilon j) →
        ∃ side : ℝ, BranchJetsIn X room B mark power Q keep K V side jets lead := by
  classical
  obtain ⟨N₂, openN₂, inN₂, trialsS⟩ := exists_higherJetTargetTrials W.chart (opened₀.inter opened₀)
    ⟨inside₀, inside₀⟩ openRoom inRoom
  obtain ⟨N₃, openN₃, inN₃, trialsG⟩ := exists_higherJetTargetTrials W.chart opened₀ inside₀ openRoom inRoom
  obtain ⟨ρ, ρ0, ball₂⟩ := Metric.isOpen_iff.mp (openN₂.inter openN₃) _ ⟨inN₂, inN₃⟩
  have region : farFree F X.level ⊆ X.square.context.freeDomain := by rw [X.context]; exact subset_rfl
  intro T
  obtain ⟨V₁, openV₁, inV₁, every⟩ := X.square.roomBranchTestJets oneRoom anchors X.level_nonneg region room B ρ0 T
  refine ⟨V₁ ∩ ball b ρ, openV₁.inter isOpen_ball, ⟨inV₁, mem_ball_self ρ0⟩,
    fun {order'} raised keep K orders fits => ?_⟩
  obtain ⟨jets₂, branch⟩ := every (higherOrder keep K + 2) fits
  obtain ⟨jetsF, servesF⟩ := floorServes order'
  refine ⟨max (max (max jetsF jets₂) (higherOrder keep K + 2)) jetsF,
    fun Q₀ inside jetQ capped taylorQ => ?_⟩
  obtain ⟨leadQ, leadQ0, serveAt⟩ := servesF Q₀ jetQ taylorQ capped
  refine ⟨max (max leadQ leadQ) leadQ + 6, by linarith [le_max_right (max leadQ leadQ) leadQ],
    fun Q same below => ?_⟩
  obtain ⟨sideQ, families⟩ := serveAt Q same below
  have taylor : Q.taylorOrder ≤ order' := by rw [same.taylorOrder]; exact taylorQ
  have insideQ : roomC ⊆ Q.ordinary.larger := by rw [same.ordinary]; exact inside
  exact exists_branchJets_led X anchors room B leadQ0
    (JointGrowth.ServesRequestAt.raise (JointGrowth.ServesStartsAt.requestAt families) raised) taylor insideQ trialsS
    trialsG ρ0 ball₂ keep K orders branch

#print axioms pathInputAlong_graph
#print axioms exists_branchJets_led
#print axioms exists_branchJets_at
#print axioms exists_branchJets
#print axioms exists_roomBranchJets

end Hilbert16.CleanRoom
