import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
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
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.AngularOrderBound
import Hilbert16.CleanRoom.Calculus.AngularReadLeads
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.BroadTaylorFit
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ColumnJets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarRay
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.LowerEndFromFloor
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.ReadyRay
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.ExactZeroCharts.PacketRequestWitness
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.RequestRooms.AngularRooms
/-! # The equations of a square on the tubes around the branch

Over a tuned family of tests of the new chart, explicit from their working starts and slow on the whole forward range,
take all points of all usable bands, in each fibre all states within a fixed multiple of the Taylor error of the
branch, and every lower end before the point. These are complex targets of trials of the wide chart started at the
lower ends; the heights and the jets of the curves are at most one vanishing modulus, so the trials are slow after
every start. All equations of the square are read there at the determinations of the chart, with one bound and one
common threshold, a lead past a lower end where a threshold fixed with the family is ready.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,197–241,660–664,663–709,795–869,927–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

open private scalarTaylor_gap from Hilbert16.CleanRoom.Calculus.BroadTaylorFit

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- The points of the angular rooms have small heights far out. Source: `02-flags.tex:288–295,352–364`. -/
theorem roomHeight_le {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) {i : ι} {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
    |z.im| ≤ A.commonBound ^ 2 * Real.exp (-z.re) := by
  let G := (A.test i).geometry
  let P := (A.test i).path
  let K := A.commonBound
  have K0 : 0 < K := A.commonBound_positive
  have c0 := G.constant_positive
  have cK : G.constant ≤ K := A.geometry_bound i
  have past := hz.1
  have cut : P.start < z.re := (A.test i).path_backstep.trans_lt ((A.test i).cut_lt_re_of_mem_room hz)
  have last : j ≤ P.smallestNode := by
    have := P.smallest_last
    rw [Fin.le_def]
    omega
  have slow : P.rate P.smallestNode z.re ≤ P.rate j z.re := by
    rcases last.eq_or_lt with h | h
    · rw [h]
    · exact (G.real_rate_order sign j j P.smallestNode z.re past h).le
  have clock := (G.real_rate_bounds sign j P.smallestNode z.re past).1
  rw [P.smallest_log z.re cut] at clock
  have rate : Real.exp z.re / K ≤ P.rate j z.re :=
    ((div_le_div_of_nonneg_left (Real.exp_pos _).le c0 cK).trans clock).trans slow
  have rate0 : 0 < P.rate j z.re := G.rates_positive sign j z.re past
  refine (G.angular_width sign j z hz).trans ?_
  rw [div_le_iff₀ rate0]
  have h : K * Real.exp (-z.re) * (Real.exp z.re) = K := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have paid := mul_le_mul_of_nonneg_left rate (show 0 ≤ K ^ 2 * Real.exp (-z.re) by positivity)
  calc
    G.constant ≤ K := cK
    _ = K ^ 2 * Real.exp (-z.re) * (Real.exp z.re / K) := by
      field_simp
      nlinarith
    _ ≤ _ := paid

/-- A column of a test at which its ordinary point is near the germ, the branch is defined, and the test runs on
the frame of the chart along the branch. Source: `04-calculus.tex:46–57,663–694,795–811`. -/
structure BranchColumn {S : CoreSquare P} (D : PacketCore Tag F (n + q) (Fin.append b u)) (room : CoreRoom S)
    (B : RealOrdinaryBranch room.problem) (N : Set (Space n)) {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (t : ℝ) : Prop where
  near : T.ordinary.real_reference t ∈ N
  source : packetRealSourcePath T t ∈ room.problem.sourceDomain
  frame : ∀ᶠ s in 𝓝 t, T.path.referenceBackground s =
    D.realBackgroundFunction (realOrdinaryGraphInput (packetRealSourcePath T s) (B.value (packetRealSourcePath T s)))

private theorem jet_abs (f : ℝ → ℝ) (e : ℕ) (t : ℝ) : ‖realJet e (fun s => (f s : ℂ)) t‖ = |iteratedDeriv e f t| := by
  rw [show realJet e (fun s => (f s : ℂ)) t = ((iteratedDeriv e f t : ℝ) : ℂ) from
    congrFun (Hilbert16.ImplicitRoots.realJet_ofReal e f) t, Complex.norm_real, Real.norm_eq_abs]

/-- The equations of a square read in the tubes around the branch at all far points of a tuned family, explicit from its
working starts and slow on its whole forward range, over real points of `N`, after the side weight, the join ceilings
and the orders `jets` of the family. The reads in the rooms and inside the sides hold a lead past a lower end beyond
the cut where a threshold fixed with the family is ready and from one unit before which the free points stay in the free
room.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,197–241,660–664,663–709,795–869,927–939`. -/
def BranchReadsLowerIn {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (power : ℝ)
    (Q : PacketRequest m (n + q) k (Fin.append b u)) (J : ℕ) (weight₀ power₀ outer : ℝ) (N : Set (Space n)) (side : ℝ)
    (join : Fin m → ℝ) (jets : ℕ) (lead : ℝ) : Prop :=
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
        side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) → jets ≤ R.jetOrder →
        jets ≤ R.taylorOrder → R.backstep < Q.backstep → A.InAngularRooms → (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep)) → SlowForward A →
        Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) → ∀ E : ℝ, 0 ≤ E →
          ∃ (start : RateThreshold m) (M p : ℝ), CommonFar A start ∧ 0 < M ∧ 0 < p ∧
          ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
            ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
              far.Ready (A.test i).path z.re → BranchColumn W.chart room B N (A.test i) z.re →
              ∀ v : ComplexSpace q, ‖v - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) →
                ∀ lower : ℝ, (A.test i).workingAnchor - R.backstep < lower → start.Ready (A.test i).path lower →
                  FreeRay W.chart (A.test i).path (lower - 1) → lower + lead < z.re →
                  (∀ sign, mark (A.test i).path.freeLog sign W.chart.firstBand =
                    W.chart.realLift (realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re)
                      (B.value (packetRealSourcePath (A.test i) z.re)))) ∧
                  (∀ c, ∃ r : RepresentativeAt ((S.tuple.core c).raw sign ⟨j.castSucc, 0⟩)
                    (mark (A.test i).path.freeLog sign j) (ordinaryGraphInput ((A.test i).input z) v),
                  BandRead (S.tuple.core c) Q M weight ε
                    (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
                  (((A.test i).geometry.room sign j).good z.re - ((A.test i).geometry.room sign j).collarWidth z.re <
                      signedHeight sign z →
                    BandSeam (S.tuple.core c) Q (ε * Real.exp (-weight * (A.test i).path.referenceLog j z.re))
                      (mark (A.test i).path.freeLog) r ∧
                    OwnSeam W.chart (S.tuple.core c) Q M p (mark (A.test i).path.freeLog) r)) ∧
                  (weight₀ ≤ (A.test i).geometry.sideWeight → (A.test i).geometry.sidePower ≤ outer →
                    InsideSide W.chart weight₀ power₀ sign j (mark (A.test i).path.freeLog sign j)
                      (ordinaryGraphInput ((A.test i).input z) v))

/-- The equations of a square read in the tubes around the branch at all far points of a tuned family, explicit from its
working starts, slow on its whole forward range and with its consecutive gaps at least one after its common starts, over
real points of `N`, after the side weight, the join ceilings and the orders `jets` of the family: at every far column
a distance past the working anchor of its member, the distance fixed with the family, the weight and the accuracy.
Source: `02-flags.tex:305–336`; `03-separation.tex:91–147`; `04-calculus.tex:46–77,197–241,663–713,795–869,927–939`. -/
def BranchReadsIn {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (power : ℝ)
    (Q : PacketRequest m (n + q) k (Fin.append b u)) (J : ℕ) (weight₀ power₀ outer : ℝ) (N : Set (Space n)) (side : ℝ)
    (join : Fin m → ℝ) (jets : ℕ) (lead : ℝ) : Prop :=
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
        side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) → jets ≤ R.jetOrder →
        jets ≤ R.taylorOrder → R.backstep < Q.backstep → A.InAngularRooms → (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep)) → SlowForward A →
        (∀ i u, (A.test i).geometry.commonStart < u → (LeftSlack.consecutiveFloor m).Ready (A.test i).path u) →
        Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) → ∀ E : ℝ, 0 ≤ E →
          ∃ M p : ℝ, 0 < M ∧ 0 < p ∧
          ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
            ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
              far.Ready (A.test i).path z.re → (A.test i).workingAnchor - R.backstep + lead ≤ z.re →
              BranchColumn W.chart room B N (A.test i) z.re →
              ∀ v : ComplexSpace q, ‖v - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) →
                (∀ sign, mark (A.test i).path.freeLog sign W.chart.firstBand =
                  W.chart.realLift (realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re)
                    (B.value (packetRealSourcePath (A.test i) z.re)))) ∧
                (∀ c, ∃ r : RepresentativeAt ((S.tuple.core c).raw sign ⟨j.castSucc, 0⟩)
                    (mark (A.test i).path.freeLog sign j) (ordinaryGraphInput ((A.test i).input z) v),
                  BandRead (S.tuple.core c) Q M weight ε
                    (fun l => (A.test i).path.referenceLog (F.freeNode l) z.re) r ∧
                  (((A.test i).geometry.room sign j).good z.re - ((A.test i).geometry.room sign j).collarWidth z.re <
                      signedHeight sign z →
                    BandSeam (S.tuple.core c) Q (ε * Real.exp (-weight * (A.test i).path.referenceLog j z.re))
                      (mark (A.test i).path.freeLog) r ∧
                    OwnSeam W.chart (S.tuple.core c) Q M p (mark (A.test i).path.freeLog) r)) ∧
                (weight₀ ≤ (A.test i).geometry.sideWeight → (A.test i).geometry.sidePower ≤ outer →
                  InsideSide W.chart weight₀ power₀ sign j (mark (A.test i).path.freeLog sign j)
                    (ordinaryGraphInput ((A.test i).input z) v))

/-- The equations of a square are read in the tubes around the branch from the reads of the equations in one box,
their sides in another, the trials in both and the jets of the branch in a neighbourhood.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,197–241,663–709,795–869,927–939`. -/
theorem exists_branchReads_at {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} {J : ℕ} (orders : order ≤ J)
    (Q : PacketRequest m (n + q) k (Fin.append b u)) {weight₀ power₀ outer : ℝ}
    {sideR backR : ℝ} {joinR : Fin m → ℝ} {jetsR : ℕ} {boxR : Set (ComplexSpace (n + q))}
    (joinR0 : ∀ j, 0 < joinR j ∧ (j ∈ Q.retainedJoins → Q.maximumJoinEpsilon j ≤ 16 * joinR j)) (backR0 : 0 ≤ backR)
    {leadR : ℝ} (leadR0 : 0 ≤ leadR)
    (reads : JointBandReadsIn W.chart mark order power (fun c => S.tuple.core c) Q sideR backR joinR jetsR boxR leadR)
    {sideL leadI : ℝ} {jetsL : ℕ} {backstepL : ℝ} {boxL : Set (ComplexSpace (n + q))} (backL : Q.backstep < backstepL)
    (leadI0 : 0 ≤ leadI)
    (inside : InsideSideIn W.chart mark order power weight₀ power₀ outer Q.maximumJoinEpsilon sideL leadI jetsL backstepL
      boxL)
    {N₂ : Set (Space (n + q))} (trials : TargetTrialsIn W.chart univ (boxR ∩ boxL) N₂) {ρ : ℝ} (ρ0 : 0 < ρ)
    (ball₂ : ball (Fin.append b u) ρ ⊆ N₂) {N₁ : Set (Space n)} {jets₂ : ℕ}
    (branch : X.square.BranchTestJetsIn room B (J + 2) N₁ jets₂ ρ) :
    ∃ (side : ℝ) (join : Fin m → ℝ),
      (∀ j, 0 < join j ∧ (j ∈ Q.retainedJoins → Q.maximumJoinEpsilon j ≤ 16 * join j)) ∧
      BranchReadsLowerIn X room B mark power Q J weight₀ power₀ outer (N₁ ∩ ball b ρ) side join
        (max (max (max jetsR jetsL) jets₂) (J + 2)) (backR + leadR + leadI) := by
  classical
  let side := max sideR sideL
  let join (j : Fin m) := min (joinR j) (Q.maximumJoinEpsilon j / 4)
  let jets₁ := max jetsR jetsL
  have join0 (j : Fin m) : 0 < join j ∧ (j ∈ Q.retainedJoins → Q.maximumJoinEpsilon j ≤ 16 * join j) := by
    refine ⟨lt_min (joinR0 j).1 (div_pos (Q.maximumJoinEpsilon_positive j) four_pos), fun h => ?_⟩
    have least : Q.maximumJoinEpsilon j / 16 ≤ join j :=
      le_min (by linarith [(joinR0 j).2 h]) (by linarith [Q.maximumJoinEpsilon_positive j])
    linarith
  refine ⟨side, join, join0, ?_⟩
  intro R ι A weight joins jet taylor back angular tuned explicit slowA control inner less powers E E0
  obtain ⟨control⟩ := control
  obtain ⟨μ, slowBound⟩ := slowA
  have jetsOf {x : ℕ} (h : max (max jets₁ jets₂) (J + 2) ≤ x) : jets₁ ≤ x ∧ jets₂ ≤ x ∧ J + 2 ≤ x :=
    ⟨((le_max_left _ _).trans (le_max_left _ _)).trans h, ((le_max_right _ _).trans (le_max_left _ _)).trans h,
      (le_max_right _ _).trans h⟩
  obtain ⟨K, farB, K0, commonB, estimate⟩ := branch A (jetsOf jet).2.1 (jetsOf taylor).2.1 tuned
  obtain ⟨farR, commonR, rays⟩ := controlledFamily_farRay anchors.flag_saturated A tuned W.level_nonneg
  let c₀ := A.commonBound
  have c₀0 : 0 < c₀ := A.commonBound_positive
  let M₁ : ℝ := c₀ + K * (c₀ + 1)
  have M₁0 : 0 < M₁ := by positivity
  let D₁ : ℝ := control.constant + control.constant * ((R.taylorOrder + 1 - (J + 3) : ℕ) : ℝ)
  have cc := control.constant_positive
  have D₁0 : 0 ≤ D₁ := by positivity
  obtain ⟨least, least0, make⟩ := trials order J orders M₁ (max E D₁) M₁0 (E0.trans (le_max_left _ _))
  -- far heights are small
  have shrink : Tendsto (fun t : ℝ => c₀ ^ 2 * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (c₀ ^ 2)
  obtain ⟨U, low⟩ := eventually_atTop.mp (shrink.eventually (eventually_le_nhds (lt_min one_pos least0)))
  obtain ⟨farU, commonU, late⟩ := exists_commonFar_clock A U
  let far₀ : RateThreshold m := ⟨farB.comparisons ++ (farR.comparisons ++ farU.comparisons)⟩
  have common₀ : CommonFar A far₀ := commonB.append (commonR.append commonU)
  -- the points with their states and every lower end of a free ray before them
  let κ := {p : ι × Bool × Fin m × ℂ × ComplexSpace q × ℝ // p.2.2.2.1 ∈ usablePacketBand (A.test p.1) p.2.1 p.2.2.1 ∧
    0 < signedHeight p.2.1 p.2.2.2.1 ∧ far₀.Ready (A.test p.1).path p.2.2.2.1.re ∧
    BranchColumn W.chart room B (N₁ ∩ ball b ρ) (A.test p.1) p.2.2.2.1.re ∧
    ‖p.2.2.2.2.1 - branchTaylor B.value (A.test p.1) (J + 2) p.2.2.2.1‖ ≤ E * |p.2.2.2.1.im| ^ (J + 3) ∧
    (A.test p.1).workingAnchor - R.backstep ≤ p.2.2.2.2.2 ∧ p.2.2.2.2.2 < p.2.2.2.1.re ∧
    FreeRay W.chart (A.test p.1).path p.2.2.2.2.2}
  let member (a : κ) : ι := a.1.1
  let point (a : κ) : ℂ := a.1.2.2.2.1
  let state (a : κ) : ComplexSpace q := a.1.2.2.2.2.1
  let lowerOf (a : κ) : ℝ := a.1.2.2.2.2.2
  let T (a : κ) := A.test (member a)
  have usable (a : κ) : point a ∈ usablePacketBand (T a) a.1.2.1 a.1.2.2.1 := a.2.1
  have column (a : κ) : BranchColumn W.chart room B (N₁ ∩ ball b ρ) (T a) (point a).re := a.2.2.2.2.1
  have closeA (a : κ) : ‖state a - branchTaylor B.value (T a) (J + 2) (point a)‖ ≤ E * |(point a).im| ^ (J + 3) :=
    a.2.2.2.2.2.1
  have lowerAfter (a : κ) : (T a).workingAnchor - R.backstep ≤ lowerOf a := a.2.2.2.2.2.2.1
  have lowerBefore (a : κ) : lowerOf a < (point a).re := a.2.2.2.2.2.2.2.1
  have lowerRay (a : κ) : FreeRay W.chart (T a).path (lowerOf a) := a.2.2.2.2.2.2.2.2
  have cut (a : κ) : (T a).workingAnchor - R.backstep < (point a).re := (T a).cut_lt_re_of_mem_room (usable a).1
  have readyB (a : κ) : farB.Ready (T a).path (point a).re := fun e he => a.2.2.2.1 e (List.mem_append_left _ he)
  have readyU (a : κ) : farU.Ready (T a).path (point a).re := fun e he =>
    a.2.2.2.1 e (List.mem_append_right _ (List.mem_append_right _ he))
  have height (a : κ) : |(point a).im| ≤ c₀ ^ 2 * Real.exp (-(point a).re) := roomHeight_le A (usable a).1
  have small (a : κ) : |(point a).im| ≤ min 1 least := (height a).trans (low _ (late _ _ (cut a) (readyU a)))
  have dom (a : κ) : (((point a).re : ℝ) : ℂ) ∈ (T a).ordinary.domain := PacketTest.real_mem_domain _ (cut a)
  have branchAt (a : κ) := estimate (member a) (point a).re (cut a) (readyB a) (column a).near.1 (column a).source
  have ordinaryJet (a : κ) (l : Fin n) (e : ℕ) (high : e ≤ J + 2) :
      ‖realJet e (fun s => ((T a).ordinary.real_reference s l : ℂ)) (point a).re‖ ≤ c₀ :=
    A.ordinary_jet_bound (member a) l e (high.trans (jetsOf jet).2.2) _ (dom a) (cut a).le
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
      |iteratedDeriv e (fun s => curve a s j) (point a).re| ≤ η + K * (η + Real.exp (-Real.exp (point a).re)) := by
    have rest : 0 ≤ K * (η + Real.exp (-Real.exp (point a).re)) := by positivity
    rw [← jet_abs]
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simpa only [curve, Fin.append_left] using (ordinary l e low high).trans (le_add_of_nonneg_right rest)
    · simpa only [curve, Fin.append_right] using
        ((branchAt a).2 η nonneg ordinary e low high l).trans (le_add_of_nonneg_left nonneg)
  let data : TargetData W.chart order J M₁ (max E D₁) N₂ A κ := {
    member := member
    sign := fun a => a.1.2.1
    band := fun a => a.1.2.2.1
    point := point
    curve := curve
    target := fun a => Fin.append ((T a).ordinary.value (point a)) (state a)
    lower := lowerOf
    usable := usable
    upward := fun a => a.2.2.1
    before := lowerBefore
    after := lowerAfter
    ray := lowerRay
    smooth := fun a => by
      refine contDiffAt_pi.mpr fun j => ?_
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · have h := (analyticAt_pi_iff.mp (pathAnalytic a)) (Fin.castAdd k l)
        simp only [packetRealSourcePath, Fin.append_left] at h
        simpa only [curve, Fin.append_left] using h.contDiffAt
      · have h := (analyticAt_pi_iff.mp ((B.analytic _ (column a).source).comp (pathAnalytic a))) l
        simpa only [curve, Fin.append_right, Function.comp_apply] using h.contDiffAt
    value := fun a => by
      refine ball₂ (mem_ball_iff_norm.mpr ((pi_norm_lt_iff ρ0).mpr fun j => ?_))
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · simpa only [Pi.sub_apply, curve, Fin.append_left] using
          (norm_le_pi_norm _ l).trans_lt (mem_ball_iff_norm.mp (column a).near.2)
      · simpa only [Pi.sub_apply, curve, Fin.append_right] using (norm_le_pi_norm _ l).trans_lt (branchAt a).1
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
          (by have := (jetsOf taylor).2.2; omega) unit cc.le (fun e he => by
            obtain ⟨_, he⟩ := Finset.mem_Ico.mp he
            exact control.real_jet_bound (member a) l e (by omega) _ (dom a) (cut a).le)
        rw [Nat.add_sub_cancel, show J + 3 - 1 = J + 2 from rfl] at gap
        have order : |(point a).im| ^ (R.taylorOrder + 1) ≤ |(point a).im| ^ (J + 3) :=
          pow_le_pow_of_le_one (abs_nonneg _) unit (by have := (jetsOf taylor).2.2; omega)
        have total := norm_add_le _ _ |>.trans (add_le_add h gap)
        rw [sub_add_sub_cancel] at total
        refine total.trans ?_
        calc
          _ ≤ control.constant * |(point a).im| ^ (J + 3) +
              control.constant * ((R.taylorOrder + 1 - (J + 3) : ℕ) : ℝ) * |(point a).im| ^ (J + 3) := by gcongr
          _ = D₁ * |(point a).im| ^ (J + 3) := by dsimp only [D₁]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · simp only [curve, Fin.append_right]
        have h := (norm_le_pi_norm _ l).trans (closeA a)
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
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
      value := fun t => c₀ ^ 2 * Real.exp (-t) + (μ.value t + K * (μ.value t + Real.exp (-Real.exp t)))
      nonnegative := fun t => add_nonneg (by positivity) (add_nonneg (μ.nonnegative t)
        (mul_nonneg K0.le (add_nonneg (μ.nonnegative t) (Real.exp_pos _).le)))
      tends_zero := by
        simpa using shrink.add (μ.tends_zero.add ((μ.tends_zero.add clock).const_mul K)) }, fun a => ⟨?_, ?_⟩⟩
    · exact (height a).trans (le_add_of_nonneg_right (add_nonneg (μ.nonnegative _)
        (mul_nonneg K0.le (add_nonneg (μ.nonnegative _) (Real.exp_pos _).le))))
    · intro e low high j
      exact (curveJet a (μ.nonnegative _) (fun l e low high =>
        slowBound (member a) l e low (high.trans (jetsOf taylor).2.2) _ (cut a).le) e low high j).trans
          (le_add_of_nonneg_left (by positivity))
  obtain ⟨Y, boxed, signs, bands, points, starts, slowY, chartY, inputs, references⟩ := make A κ data slow
    fun a => (small a).trans (min_le_right _ _)
  obtain ⟨p, side_, rooms⟩ := angular
  obtain ⟨start, M, slope, commonStart, M0, slope0, final⟩ := reads (A.reindex member)
    ((le_max_left _ _).trans weight) (fun j => (joins j).trans (min_le_left _ _))
    ((le_max_left _ _).trans (jetsOf jet).1) ((le_max_left _ _).trans (jetsOf taylor).1) back
    ⟨p, side_, fun a => rooms (member a)⟩ (fun a => tuned (member a)) (fun a => explicit (member a)) inner less
    (fun a => powers (member a)) Y (boxed.trans inter_subset_left) (slowY _)
  obtain ⟨farI, commonI, insides⟩ := inside (A.reindex member) ((le_max_right _ _).trans weight)
    (fun j => by linarith [(joins j).trans (min_le_right _ _)]) ((le_max_right _ _).trans (jetsOf jet).1)
    ((le_max_right _ _).trans (jetsOf taylor).1) (back.trans backL)
    ⟨p, side_, fun a => rooms (member a)⟩ (fun a => explicit (member a)) inner less (fun a => powers (member a)) Y
    (boxed.trans inter_subset_right)
  -- the reads start the trials a lead after the given lower ends, where the threshold of the starts is ready on a ray
  obtain ⟨H₄, common₄, rayStart⟩ := CommonFar.exists_readyRay (A.reindex member) commonStart
  obtain ⟨H₅, common₅, rayInside⟩ := CommonFar.exists_readyRay (A.reindex member) commonI
  refine ⟨⟨start.comparisons ++ (H₄.comparisons ++ H₅.comparisons)⟩, M, slope,
    commonStart.append (common₄.append common₅), M0, slope0, fun weight ε hε => ?_⟩
  obtain ⟨far₁, common₁, read⟩ := final weight ε hε
  refine ⟨⟨far₀.comparisons ++ (far₁.comparisons ++ farI.comparisons)⟩, common₀.append (common₁.append commonI), ?_⟩
  intro i sign j z hz upward ready column v close
  have ready₀ : far₀.Ready (A.test i).path z.re := fun x hx => ready x (List.mem_append_left _ hx)
  have ready₁ : far₁.Ready (A.test i).path z.re := fun x hx =>
    ready x (List.mem_append_right _ (List.mem_append_left _ hx))
  have readyI : farI.Ready (A.test i).path z.re := fun x hx =>
    ready x (List.mem_append_right _ (List.mem_append_right _ hx))
  have readyR : farR.Ready (A.test i).path z.re := fun x hx =>
    ready₀ x (List.mem_append_right _ (List.mem_append_left _ hx))
  -- the point with a lower end before it
  let pointAt (lower : ℝ) (after : (A.test i).workingAnchor - R.backstep ≤ lower) (before : lower < z.re)
      (ray : FreeRay W.chart (A.test i).path lower) : κ :=
    ⟨(i, sign, j, z, v, lower), hz, upward, ready₀, column, close, after, before, ray⟩
  have target (a : κ) (memberA : member a = i) (pointA : point a = z) (stateA : state a = v) :
      ordinaryGraphInput ((A.test i).input z) v =
        Fin.append (data.target a) fun l => Complex.exp ((A.test (data.member a)).path.freeLog (data.point a) l) := by
    change _ = Fin.append (Fin.append ((A.test (member a)).ordinary.value (point a)) (state a))
      fun l => Complex.exp ((A.test (member a)).path.freeLog (point a) l)
    rw [memberA, pointA, stateA]
    funext l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
        simp only [ordinaryGraphInput, PacketTest.input, Fin.append_left, Fin.append_right]
    · simp only [ordinaryGraphInput, PacketTest.input, Fin.append_right]
  -- the trial from a lead after the given lower end
  refine fun lower cutL readyL rayL leadL => ?_
  have readyS : start.Ready (A.test i).path lower := fun e he => readyL e (List.mem_append_left _ he)
  have readyH : H₄.Ready (A.test i).path lower := fun e he =>
    readyL e (List.mem_append_right _ (List.mem_append_left _ he))
  have readyIS : H₅.Ready (A.test i).path lower := fun e he =>
    readyL e (List.mem_append_right _ (List.mem_append_right _ he))
  have before : lower + backR < z.re := by linarith [leadR0, leadI0]
  let a := pointAt (lower + backR) (by linarith [cutL]) before fun t ht => rayL t (by linarith)
  have here := read a (by rw [points]; exact ready₁)
  rw [inputs a, signs, bands, points] at here
  have realA (t : ℝ) (past : Y.start a - backR < t) :
      freePathInput (A.test i).path (Y.tests.reference a) t ∈ W.chart.realDomain := by
    rw [starts] at past
    change lower + backR - backR < t at past
    refine (W.chart.real_domain_product _).mpr ⟨?_, ?_⟩
    · simpa only [freePathInput, Fin.append_left] using chartY a t
    · simpa only [freePathInput, Fin.append_right] using rayL t (by linarith)
  obtain ⟨marksA, readsA⟩ := here backR le_rfl
    ⟨by rw [starts]; change (A.test i).workingAnchor - R.backstep < lower + backR - backR; linarith [cutL],
      by rw [starts]; change start.Ready _ (lower + backR - backR); rw [add_sub_cancel_right]; exact readyS,
      by rw [starts]; exact rayStart a lower cutL readyH (lower + backR) (by linarith),
      slowY _, realA⟩
  refine ⟨fun s => ?_, fun c => ?_, fun weightLe powerLe => ?_⟩
  · refine (marksA s).trans (congrArg W.chart.realLift ?_)
    have e : freePathInput (A.test i).path (Y.tests.reference a) z.re =
        freePathInput (A.test i).path (curve a) z.re := by
      funext l
      refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · simp only [freePathInput, Fin.append_left]
        exact congrFun (references a) l
      · simp only [freePathInput, Fin.append_right]
    exact e.trans (freePathInput_graph (A.test i).path (A.test i).ordinary.real_reference B.value z.re)
  · have got := readsA
      (by
        rw [starts]
        change lower + backR + leadR < z.re
        have leadZ : lower + (backR + leadR + leadI) < z.re := leadL
        linarith) c
    rw [target a rfl rfl rfl]
    exact got
  · have within := insides a (FrameTrials.ServedWith.of_room (by rw [points]; exact readyI)
      (by rw [starts]; change (A.test i).workingAnchor - R.backstep < lower + backR; linarith [cutL])
      (by rw [starts]; exact rayInside a lower cutL readyIS (lower + backR) (by linarith)) (by
      rw [starts, points]
      change lower + backR + leadI < z.re
      have leadZ : lower + (backR + leadR + leadI) < z.re := leadL
      linarith [leadR0]))
    rw [inputs a, signs, bands] at within
    rw [target a rfl rfl rfl]
    exact within weightLe powerLe

/-- The reads past lower ends give the reads at every far column the lead and six past the cut, on a family with its
consecutive gaps at least one after its common starts: the lower end is a whole number of steps of at most one before
the column, so the length reads only the lead.
Source: `02-flags.tex:305–336,409–419`; `04-calculus.tex:34–77,223–241,663–713,795–869`. -/
theorem BranchReadsLowerIn.points {S : RealSquarePacketSystem P} {W : WideChart S.context} {X : WideSquare S W}
    {room : CoreRoom X.square} {B : RealOrdinaryBranch room.problem} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {power : ℝ} {Q : PacketRequest m (n + q) k (Fin.append b u)} {J : ℕ} {weight₀ power₀ outer : ℝ}
    {N : Set (Space n)} {side : ℝ} {join : Fin m → ℝ} {jets : ℕ} {S₀ : FlagSequence F} (sat : Saturated S₀)
    {lead : ℝ} (lead0 : 0 ≤ lead)
    (h : BranchReadsLowerIn X room B mark power Q J weight₀ power₀ outer N side join jets lead) :
    BranchReadsIn X room B mark power Q J weight₀ power₀ outer N side join jets (lead + 6) := by
  intro R ι A weight joins jet taylor back angular tuned explicit slowA floor control inner less powers E E0
  obtain ⟨start, M, p, commonStart, M0, p0, reads⟩ :=
    h A weight joins jet taylor back angular tuned explicit slowA control inner less powers E E0
  obtain ⟨H, commonH, lowerOf⟩ := exists_lowerEnds_from_cut sat A tuned floor W.level_nonneg commonStart lead0
  refine ⟨M, p, M0, p0, fun weight ε ε0 => ?_⟩
  obtain ⟨far, commonFar, each⟩ := reads weight ε ε0
  refine ⟨⟨far.comparisons ++ H.comparisons⟩, commonFar.append commonH,
    fun i sign j z usable upward ready distant column v close => ?_⟩
  obtain ⟨readyFar, readyH⟩ := (RateThreshold.ready_append far H).mp ready
  have readsLower := each i sign j z usable upward readyFar column v close
  obtain ⟨lower, cut, startReady, freeFar, before⟩ := lowerOf i z.re readyH distant
  exact readsLower lower cut startReady (fun t past => W.region (freeFar t past)) before

/-- The equations of a square are read in the tubes around the branch at all far points of a tuned family, with one
lead for every request of a class: the band reads, the services and the inside sides of the class have one lead each.
Source: `03-separation.tex:91–147,191–204`; `04-calculus.tex:46–77,197–241,663–709,795–869,927–939`. -/
theorem exists_branchReads {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    {power : ℝ} (leads : ∀ c, ChartReadLeads (S.tuple.core c) W.chart power mark) (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem)
    {order : ℕ} (serve : ServesFrame W.chart mark order power) {J : ℕ} (orders : order ≤ J)
    (Q₀ : PacketRequest m (n + q) k (Fin.append b u)) (germ : OrdinaryRequirementsAtGerm Q₀) (T : ℕ)
    (deep : 7 ≤ order) {weight₀ power₀ outer : ℝ} (weight0 : 0 ≤ weight₀) (strict : outer < power₀) (top : power₀ ≤ 4)
    (lowPower : 2 ≤ power₀) :
    ∃ cap : Fin m → ℝ, (∀ j, 0 < cap j) ∧ ∀ Q : PacketRequest m (n + q) k (Fin.append b u), KeepsLabels Q₀ Q →
      Q.OrdersBelow T → ∃ lead : ℝ, 0 ≤ lead ∧ ∀ Q' : PacketRequest m (n + q) k (Fin.append b u),
      Q.SameBeforeCeiling Q' → (∀ j, Q'.maximumJoinEpsilon j ≤ cap j) → GapTransitionsAtJoins Q' →
    ∃ (N : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ), IsOpen N ∧ b ∈ N ∧
      (∀ j, 0 < join j ∧ (j ∈ Q'.retainedJoins → Q'.maximumJoinEpsilon j ≤ 16 * join j)) ∧
      BranchReadsIn X room B mark power Q' J weight₀ power₀ outer N side join jets lead := by
  classical
  obtain ⟨c, c0, readsAll⟩ := serve.bandReads
    (fun c => S.tuple.core c) (fun c => (S.tuple.background c).trans W.background.symm)
    (fun c => (S.tuple.logarithm c).trans W.logarithm.symm) leads
    (LeftSlack.blockShape_of_saturated anchors.flag_saturated) Q₀ germ T
  obtain ⟨leadI, leadI0, insideAll⟩ := serve.insideSideLed deep weight0 strict top lowPower
    (serve.ceiling_positive (sideOrder m (n + q) k (Fin.append b u))) fun _ => le_rfl
  refine ⟨fun j => min (c j) (serve.ceiling (sideOrder m (n + q) k (Fin.append b u)) j),
    fun j => lt_min (c0 j) (serve.ceiling_positive _ j), fun Q keeps below => ?_⟩
  obtain ⟨leadR, backR, leadR0, backR0, readsQ⟩ := readsAll Q keeps below
  refine ⟨backR + leadR + leadI + 6, by linarith, fun Q' same small gaps => ?_⟩
  obtain ⟨sideR, joinR, jetsR, boxR, joinR0, openR, inR, reads⟩ :=
    readsQ Q' same (fun j => (small j).trans (min_le_left _ _)) gaps
  obtain ⟨sideL, jetsL, backstepL, boxL, backL, openL, inL, inside⟩ :=
    insideAll Q'.backstep Q'.maximumJoinEpsilon_positive fun j => (small j).trans (min_le_right _ _)
  obtain ⟨N₂, openN₂, inN₂, trials⟩ := exists_targetTrials W.chart isOpen_univ (mem_univ _) (openR.inter openL)
    ⟨inR, inL⟩
  obtain ⟨ρ, ρ0, ball₂⟩ := Metric.isOpen_iff.mp openN₂ _ inN₂
  have region : farFree F X.level ⊆ X.square.context.freeDomain := by rw [X.context]; exact subset_rfl
  obtain ⟨N₁, jets₂, openN₁, inN₁, branch⟩ := X.square.branchTestJets X.reads anchors X.level_nonneg region room B
    (J + 2) ρ0
  obtain ⟨side, join, join0, h⟩ := exists_branchReads_at X anchors room B orders Q' joinR0 backR0 leadR0 reads backL leadI0
    inside trials ρ0 ball₂ branch
  have lead0 : 0 ≤ backR + leadR + leadI := by linarith
  exact ⟨N₁ ∩ ball b ρ, side, join, _, openN₁.inter isOpen_ball, ⟨inN₁, mem_ball_self ρ0⟩, join0,
    h.points anchors.flag_saturated lead0⟩

/-- Over a square read in one room for every order and a chart which serves every request in one neighbourhood with the
starts of its trials and one lead per class, with angular laws of one room, the equations are read in the tubes around
the branch below one cap of the angles fixed before the orders and a floor of the ceilings of the service, for each
bound of the orders in one neighbourhood for every request which keeps the labels of a base request and has its orders
below the bound, and every order of the branch two below the bound, with one lead for every request of a class.
Source: `03-separation.tex:91–147,191–204`; `04-calculus.tex:46–77,197–241,663–709,795–869,927–939`. -/
theorem exists_roomBranchReads {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (oneRoom : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem) {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    {near₀ : Set (ComplexSpace (n + q))}
    (serves : OrderJetCeilings (JointGrowth.ServesStartsLed W.chart mark order power near₀))
    (opened₀ : IsOpen near₀) (inside₀ : complexify (Fin.append b u) ∈ near₀)
    (leads : ∀ c, RoomReadLeads (S.tuple.core c) W.chart power mark) (Q₀ : PacketRequest m (n + q) k (Fin.append b u))
    (germ₀ : OrdinaryRequirementsAtGerm Q₀) (deep : 7 ≤ order) {weight₀ power₀ outer : ℝ} (weight0 : 0 ≤ weight₀)
    (strict : outer < power₀) (top : power₀ ≤ 4) (lowPower : 2 ≤ power₀) {floor : Fin m → ℝ}
    (floor0 : ∀ j, 0 < floor j)
    (floorServes : ∀ T : ℕ, ∃ jets : ℕ, ∀ Wf : PacketRequest m (n + q) k (Fin.append b u), Wf.jetOrder ≤ T →
      Wf.taylorOrder ≤ T → (∀ j, Wf.maximumJoinEpsilon j ≤ floor j) →
      JointGrowth.ServesStartsLed W.chart mark order power near₀ jets Wf) :
    ∃ cap : Fin m → ℝ, (∀ j, 0 < cap j) ∧
    ∀ T : ℕ, ∃ N : Set (Space n), IsOpen N ∧ b ∈ N ∧ ∀ J : ℕ, order ≤ J → J + 2 ≤ T → ∃ jets : ℕ,
      ∀ Q : PacketRequest m (n + q) k (Fin.append b u), KeepsLabels Q₀ Q → Q.OrdersBelow T →
      ∃ lead : ℝ, 0 ≤ lead ∧ ∀ Q' : PacketRequest m (n + q) k (Fin.append b u), Q.SameBeforeCeiling Q' →
      (∀ j, Q'.maximumJoinEpsilon j ≤ cap j) → GapTransitionsAtJoins Q' →
      ∃ (side : ℝ) (join : Fin m → ℝ),
      (∀ j, 0 < join j ∧ (j ∈ Q'.retainedJoins → Q'.maximumJoinEpsilon j ≤ 16 * join j)) ∧
      BranchReadsIn X room B mark power Q' J weight₀ power₀ outer N side join jets lead := by
  classical
  let O := (ExactZeroCharts.packet_request_nonempty m (n + q) k (Fin.append b u)).some
  have openL : IsOpen (O.ordinary.larger ∩ near₀) := O.ordinary.larger_open.inter opened₀
  have inL : complexify (Fin.append b u) ∈ O.ordinary.larger ∩ near₀ :=
    ⟨O.ordinary.closure_inside (subset_closure O.ordinary.contains_germ), inside₀⟩
  have region : farFree F X.level ⊆ X.square.context.freeDomain := by rw [X.context]; exact subset_rfl
  obtain ⟨leadI, leadI0, insideAll⟩ := JointGrowth.ServesStartsLed.roomInsideSideLed serves deep weight0 strict top
    lowPower (serves.ceiling_positive (sideOrder m (n + q) k (Fin.append b u))) fun _ => le_rfl
  obtain ⟨c, c0, readsAll⟩ := JointGrowth.ServesStartsLed.roomBandReads serves
    opened₀ inside₀ (fun c => S.tuple.core c) (fun c => (S.tuple.background c).trans W.background.symm)
    (fun c => (S.tuple.logarithm c).trans W.logarithm.symm) leads
    (LeftSlack.blockShape_of_saturated anchors.flag_saturated) Q₀ germ₀ floor0 floorServes
  refine ⟨fun j => min (c j) (serves.ceiling (sideOrder m (n + q) k (Fin.append b u)) j),
    fun j => lt_min (c0 j) (serves.ceiling_positive _ j), fun T => ?_⟩
  obtain ⟨boxR, jetsR, openR, inR, readsT⟩ := readsAll T
  obtain ⟨N₂, openN₂, inN₂, trials⟩ := exists_targetTrials W.chart isOpen_univ (mem_univ _) (openR.inter openL)
    ⟨inR, inL⟩
  obtain ⟨ρ, ρ0, ball₂⟩ := Metric.isOpen_iff.mp openN₂ _ inN₂
  obtain ⟨N₁, openN₁, inN₁, every⟩ := X.square.roomBranchTestJets oneRoom anchors X.level_nonneg region room B ρ0 T
  refine ⟨N₁ ∩ ball b ρ, openN₁.inter isOpen_ball, ⟨inN₁, mem_ball_self ρ0⟩, fun J orders fits => ?_⟩
  obtain ⟨jets₂, branch⟩ := every (J + 2) fits
  refine ⟨max (max (max jetsR (max (serves.jets (sideOrder m (n + q) k (Fin.append b u))) 7)) jets₂) (J + 2),
    fun Q keeps orders' => ?_⟩
  obtain ⟨leadR, backR, leadR0, backR0, readsQ⟩ := readsT Q keeps orders'
  refine ⟨backR + leadR + leadI + 6, by linarith, fun Q' same small gaps => ?_⟩
  obtain ⟨sideR, joinR, joinR0, reads⟩ := readsQ Q' same (fun j => (small j).trans (min_le_left _ _)) gaps
  obtain ⟨sideL, backstepL, backL, inside⟩ :=
    insideAll Q'.backstep Q'.maximumJoinEpsilon_positive fun j => (small j).trans (min_le_right _ _)
  obtain ⟨side, join, join0, h⟩ := exists_branchReads_at X anchors room B orders Q' joinR0 backR0 leadR0 reads backL leadI0
    inside trials ρ0 ball₂ branch
  have lead0 : 0 ≤ backR + leadR + leadI := by linarith
  exact ⟨side, join, join0, h.points anchors.flag_saturated lead0⟩

#print axioms exists_branchReads_at
#print axioms BranchReadsLowerIn.points
#print axioms exists_branchReads
#print axioms exists_roomBranchReads

end Hilbert16.CleanRoom
