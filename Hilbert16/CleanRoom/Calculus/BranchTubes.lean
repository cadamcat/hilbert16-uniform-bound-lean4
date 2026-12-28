import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.LocalTubeSheets
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.ResidualCurveJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.TubeComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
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
import Hilbert16.CleanRoom.Calculus.BranchPointReads
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.BroadTaylorFit
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.ColumnJets
import Hilbert16.CleanRoom.Calculus.ColumnResidual
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CoreFirstBand
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.FiberTube
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.LimitingComplexJacobian
import Hilbert16.CleanRoom.Calculus.OldTubeEquation
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestColumns
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.ExactZeroCharts.PacketRequestWitness
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FlagContours.Slice
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The comparison tubes around the branch of a square

At every far target of a tuned family of the new chart the equations of the square form a tube chart at the
determination of the free path, on an open convex tube around a ball of the size of the Taylor error. The
Taylor polynomial of the branch of the working order solves them up to the same power of the height.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–147`; `04-calculus.tex:46–77,663–709,795–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagContours
open Hilbert16.ExponentialMonomial
open scoped Topology ContDiff

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- A request for every independent word through one order, with a long backstep and with given retained joins.
Source: `04-calculus.tex:46–52,95–109`. -/
def wordRequest (m k : ℕ) {d : ℕ} (c : Space d) (N : ℕ) (β : ℝ) (held : Finset (Fin m)) {ceiling : Fin m → ℝ}
    (ceiling0 : ∀ j, 0 < ceiling j) : PacketRequest m d k c :=
  { (ExactZeroCharts.packet_request_nonempty m d k c).some with
    retainedJoins := held
    maximumJoinEpsilon := ceiling
    maximumJoinEpsilon_positive := ceiling0
    transitions := gapTransitionList held
    derivatives := Hilbert16.OrdinaryPacketPackages.wordsUpTo (n := d) (k := k) N
    derivatives_sublist := fun _ h _ sub => Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr
      (sub.length_le.trans (Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mp h))
    ordinaryDomainRequirements := []
    backstep := max 1 (β + 1)
    backstep_positive := one_pos.trans_le (le_max_left _ _) }

theorem mem_wordRequest {d N : ℕ} {c : Space d} {β : ℝ} {held : Finset (Fin m)} {ceiling : Fin m → ℝ}
    {ceiling0 : ∀ j, 0 < ceiling j} {word : List (ComplexDerivativeSlot (d + k))}
    (short : word.length ≤ N) : word ∈ (wordRequest m k c N β held ceiling0).derivatives := Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr short

/-- A word request asks the gap at every retained join. -/
theorem wordRequest_gaps {d N : ℕ} {c : Space d} {β : ℝ} {held : Finset (Fin m)} {ceiling : Fin m → ℝ}
    (ceiling0 : ∀ j, 0 < ceiling j) : GapTransitionsAtJoins (wordRequest m k c N β held ceiling0) := by
  intro sign j hj
  refine ⟨⟨sign, j, 0, 1⟩, List.mem_flatMap.mpr ⟨j, Finset.mem_toList.mpr hj, ?_⟩, rfl, rfl, rfl, one_pos⟩
  cases sign <;> simp

/-- The word requests through one order with the same retained joins agree before the ceiling: they differ at most in
the angles and the backstep. -/
theorem wordRequest_sameBeforeCeiling {d N : ℕ} {c : Space d} (β β' : ℝ) (held : Finset (Fin m))
    {ceiling ceiling' : Fin m → ℝ} (ceiling0 : ∀ j, 0 < ceiling j) (ceiling0' : ∀ j, 0 < ceiling' j) :
    (wordRequest m k c N β held ceiling0).SameBeforeCeiling (wordRequest m k c N β' held ceiling0') :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- One bound of the orders and of the lengths of the words of the word requests through one order. -/
def branchWordOrderBound (m k : ℕ) {d : ℕ} (c : Space d) (N : ℕ) : ℕ :=
  max N (max (ExactZeroCharts.packet_request_nonempty m d k c).some.jetOrder
    (ExactZeroCharts.packet_request_nonempty m d k c).some.taylorOrder)

theorem wordRequest_ordersBelow {d N : ℕ} {c : Space d} {β : ℝ} {held : Finset (Fin m)} {ceiling : Fin m → ℝ}
    (ceiling0 : ∀ j, 0 < ceiling j) : (wordRequest m k c N β held ceiling0).OrdersBelow (branchWordOrderBound m k c N) :=
  ⟨(le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _),
    fun _ hw => (Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mp hw).trans (le_max_left _ _)⟩

/-- The comparison tube at one target: the jets of the branch along the test, the tube chart at one determination
around the Taylor centre, and the residual at the working centre.
Source: `04-calculus.tex:825–912`. -/
structure BranchTube (P : OrdinaryImplicitProblem Tag F n q b u) (branch : Space (n + k) → Space q)
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (sign : Bool) (band : Fin m) (tag : Tag) (z : ℂ)
    (J N d : ℕ) (C e slope : ℝ) : Prop where
  jets : ∀ a ≤ d, ∀ l, ‖realJet a (fun s => (branch (packetRealSourcePath T s) l : ℂ)) z.re‖ ≤ C
  tube : ∃ (E : ComplexTubeEquation (n + k) q) (chart : LocalTubeChart P sign band E), chart.lift = tag ∧
    T.input z ∈ E.sourceDomain ∧
    E.linearization = (limitingComplexJacobian (squareRealLinearization P)).restrictScalars ℝ ∧
    (∀ x, ‖x - branchTaylor branch T (J + 2) z‖ ≤ e * |z.im| ^ (J + 3) → (T.input z, x) ∈ E.tube) ∧
    ‖E.equation (T.input z, branchTaylor branch T (N - 1) z)‖ < slope * |z.im| ^ N

/-- Requests for every independent word through growing orders, with given retained joins, keep the labels.
Source: `03-separation.tex:91–98`; `04-calculus.tex:46–52,223–231`. -/
theorem wordRequest_keeps {d : ℕ} {c : Space d} {N N' : ℕ} (le : N ≤ N') {β β' : ℝ} {held : Finset (Fin m)}
    {ceiling ceiling' : Fin m → ℝ} (ceiling0 : ∀ j, 0 < ceiling j) (ceiling0' : ∀ j, 0 < ceiling' j) :
    KeepsLabels (wordRequest m k c N β held ceiling0) (wordRequest m k c N' β' held ceiling0') :=
  ⟨rfl, rfl, rfl, fun _ h => mem_wordRequest ((Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mp h).trans le), rfl, rfl,
    le_rfl, le_rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The comparison tubes of the equations of a square around the branch at all far targets of a tuned family over
real points of `V`, after the side weight, the join ceilings, the orders and the backstep of the family.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–147`; `04-calculus.tex:46–77,663–709,795–939`. -/
def BranchTubesIn {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (power : ℝ) (J N d : ℕ)
    (ρ₀ weight₀ power₀ outer β : ℝ) (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ) (lead : ℝ) : Prop :=
      ∀ {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
        side ≤ R.minimumSideWeight → (∀ j, R.maximumJoinEpsilon j ≤ join j) → jets ≤ R.jetOrder →
        jets ≤ R.taylorOrder → R.backstep ≤ β → A.InAngularRooms → (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep)) → SlowForward A →
        (∀ i u, (A.test i).geometry.commonStart < u → (LeftSlack.consecutiveFloor m).Ready (A.test i).path u) →
        Nonempty (OrdinaryTaylorControl A R.taylorOrder) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
          ∃ C : ℝ, 0 < C ∧ ∀ e : ℝ, 0 ≤ e → ∃ (slope : ℝ) (far : RateThreshold m), 0 < slope ∧
            CommonFar A far ∧
            ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
              far.Ready (A.test i).path z.re → (A.test i).workingAnchor - R.backstep + lead ≤ z.re →
              BranchColumn W.chart room B V (A.test i) z.re →
              ‖B.value (packetRealSourcePath (A.test i) z.re) - u‖ < ρ₀ ∧
              (∀ sign, mark (A.test i).path.freeLog sign W.chart.firstBand =
                W.chart.realLift (realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re)
                  (B.value (packetRealSourcePath (A.test i) z.re)))) ∧
              BranchTube P B.value (A.test i) sign j (mark (A.test i).path.freeLog sign j) z J N d C e slope ∧
              (weight₀ ≤ (A.test i).geometry.sideWeight → (A.test i).geometry.sidePower ≤ outer →
                ∀ x, ‖x - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ e * |z.im| ^ (J + 3) →
                  InsideSide W.chart weight₀ power₀ sign j (mark (A.test i).path.freeLog sign j)
                    (ordinaryGraphInput ((A.test i).input z) x))

/-- Common comparison tubes for one already chosen branch family. -/
def BranchTubesForFamily {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (J N d : ℕ)
    (ρ₀ weight₀ power₀ outer : ℝ) (V : Set (Space n)) (lead : ℝ)
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ e : ℝ, 0 ≤ e → ∃ (slope : ℝ) (far : RateThreshold m), 0 < slope ∧ CommonFar A far ∧
    ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z →
      far.Ready (A.test i).path z.re → (A.test i).workingAnchor - R.backstep + lead ≤ z.re →
      BranchColumn W.chart room B V (A.test i) z.re →
      ‖B.value (packetRealSourcePath (A.test i) z.re) - u‖ < ρ₀ ∧
      (∀ sign, mark (A.test i).path.freeLog sign W.chart.firstBand =
        W.chart.realLift (realOrdinaryGraphInput (packetRealSourcePath (A.test i) z.re)
          (B.value (packetRealSourcePath (A.test i) z.re)))) ∧
      BranchTube P B.value (A.test i) sign j (mark (A.test i).path.freeLog sign j) z J N d C e slope ∧
      (weight₀ ≤ (A.test i).geometry.sideWeight → (A.test i).geometry.sidePower ≤ outer →
        ∀ x, ‖x - branchTaylor B.value (A.test i) (J + 2) z‖ ≤ e * |z.im| ^ (J + 3) →
          InsideSide W.chart weight₀ power₀ sign j (mark (A.test i).path.freeLog sign j)
            (ordinaryGraphInput ((A.test i).input z) x))

/-- The tube argument uses the equation reads of the chosen family and its
actual branch bounds. Source: `04-calculus.tex:825–939`. -/
theorem exists_branchTubesForFamily {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {J N d : ℕ} (deep : J + 3 ≤ N) (more : N ≤ d)
    {ρ₀ : ℝ} (ρ₀0 : 0 < ρ₀) {weight₀ power₀ outer r η : ℝ} (r0 : 0 < r) (η0 : 0 < η)
    (margin : SquareMarginAt P r η) {V₁ V₂ : Set (Space n)} {jets₂ : ℕ} {lead : ℝ}
    {Q : PacketRequest m (n + q) k (Fin.append b u)}
    (words : ∀ word : List (ComplexDerivativeSlot ((n + q) + k)), word.length ≤ N → word ∈ Q.derivatives)
    (branch : X.square.BranchTestJetsIn room B d V₂ jets₂ (min ρ₀ (r / 4)))
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (branchJet : jets₂ ≤ R.jetOrder) (branchTaylorOrder : jets₂ ≤ R.taylorOrder)
    (jet : d ≤ R.jetOrder) (taylor : d ≤ R.taylorOrder) (tuned : ∀ i, TunedFreeRules (A.test i).path)
    (reads : BranchPointReads X room B mark Q J weight₀ power₀ outer V₁ lead A) :
    BranchTubesForFamily X room B mark J N d ρ₀ weight₀ power₀ outer (V₁ ∩ (V₂ ∩ ball b (r / 4))) lead A := by
  classical
  have N1 : 1 ≤ N := by omega
  let ρ := min ρ₀ (r / 4)
  have ρ0 : 0 < ρ := lt_min ρ₀0 (by positivity)
  obtain ⟨K, farB, K0, commonB, estimate⟩ := branch A branchJet branchTaylorOrder tuned
  obtain ⟨Kc, Kc1, curves⟩ := exists_testColumnCurve (q := q) A (more.trans jet) (more.trans taylor)
  obtain ⟨c, w, farH, c0, c1, w0, commonH, collar⟩ := exists_collarHeight A
  obtain ⟨farL, commonL, floors⟩ := controlledFamily_lateFloors A 1 one_pos
  obtain ⟨D₀, drift⟩ := A.ordinary_room_drift
  let c₀ := A.commonBound
  have c₀0 : 0 < c₀ := A.commonBound_positive
  let C : ℝ := K * (c₀ + 1) + (‖u‖ + ρ) + 1
  have C0 : 0 < C := by positivity
  refine ⟨C, C0, fun e e0 => ?_⟩
  -- the ball of the tube contains the working centre
  let E : ℝ := e + C * N
  have E0 : 0 ≤ E := by positivity
  obtain ⟨M, _, M0, _, final⟩ := reads E E0
  let Bc : ℝ := Kc + N * C
  have Bc1 : 1 ≤ Bc := Kc1.trans (le_add_of_nonneg_right (by positivity))
  let drop : ℝ := N * w
  have drop0 : 0 ≤ drop := by positivity
  let L : ℝ := (1 / c) ^ N
  have L0 : 0 ≤ L := by positivity
  let ε := min M η
  have ε0 : 0 < ε := lt_min M0 η0
  obtain ⟨farR, commonR, read⟩ := final (N * c₀ + drop) ε ε0
  -- far heights are small
  let s₀ : ℝ := min 1 (r / (4 * (E + C * (J + 2) + |D₀| + 1)))
  have denominator : 0 < 4 * (E + C * (J + 2) + |D₀| + 1) := by positivity
  have s₀0 : 0 < s₀ := lt_min one_pos (by positivity)
  have shrink : Tendsto (fun t : ℝ => c₀ ^ 2 * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (c₀ ^ 2)
  obtain ⟨U₀, low⟩ := eventually_atTop.mp (shrink.eventually (eventually_le_nhds s₀0))
  obtain ⟨farU, commonU, late⟩ := exists_commonFar_clock A U₀
  let κ₀ := columnFactor ((n + q) + k) N
  have κ₀0 : 0 < κ₀ := columnFactor_positive _ _
  let slope : ℝ := κ₀ * (Bc ^ N * M) / (N.factorial : ℝ) + (m * N : ℕ) * (κ₀ * (Bc ^ N * (ε * L))) + 1
  have slope0 : 0 < slope := by positivity
  refine ⟨slope, ⟨farB.comparisons ++ (farH.comparisons ++ (farL.comparisons ++ (farR.comparisons ++ farU.comparisons)))⟩,
    slope0, commonB.append (commonH.append (commonL.append (commonR.append commonU))), ?_⟩
  intro i sign j z hz upward ready farther column
  let T := A.test i
  let G := T.geometry
  let t := z.re
  have cut : T.workingAnchor - R.backstep < t := T.cut_lt_re_of_mem_room hz.1
  have readyB : farB.Ready T.path t := fun x hx => ready x (List.mem_append_left _ hx)
  have readyH : farH.Ready T.path t := fun x hx => ready x (List.mem_append_right _ (List.mem_append_left _ hx))
  have readyL : farL.Ready T.path t := fun x hx =>
    ready x (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx)))
  have readyR : farR.Ready T.path t := fun x hx =>
    ready x (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx))))
  have readyU : farU.Ready T.path t := fun x hx =>
    ready x (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hx))))
  have small {sign : Bool} {j : Fin m} {z' : ℂ} (h : z' ∈ (G.room sign j).domain) (same : z'.re = t) : |z'.im| ≤ s₀ := by
    refine (roomHeight_le A h).trans ?_
    rw [same]
    exact low t (late i t cut readyU)
  obtain ⟨_, nodes, gaps⟩ := floors i t (T.path_backstep.trans_lt cut) readyL
  have logs0 (j : Fin m) : 0 ≤ T.path.referenceLog j t := zero_le_one.trans (nodes j).1
  have logOrder (i j : Fin m) (h : i ≤ j) : T.path.referenceLog j t ≤ T.path.referenceLog i t := by
    rcases h.eq_or_lt with rfl | lt
    · exact le_rfl
    · have h := gaps i j lt
      change 1 ≤ T.path.referenceLog i t - T.path.referenceLog j t at h
      linarith
  obtain ⟨close, derivative⟩ := estimate i t cut readyB column.near.2.1 column.source
  -- the jets of the branch along the test
  have jets (a : ℕ) (ha : a ≤ d) (l : Fin q) :
      ‖realJet a (fun s => (B.value (packetRealSourcePath T s) l : ℂ)) t‖ ≤ C := by
    rcases Nat.eq_zero_or_pos a with rfl | pos
    · have h₁ : ‖B.value (packetRealSourcePath T t)‖ ≤ ‖u‖ + ρ := by
        have h := norm_add_le (B.value (packetRealSourcePath T t) - u) u
        rw [sub_add_cancel] at h
        linarith
      have h₂ := norm_le_pi_norm (B.value (packetRealSourcePath T t)) l
      change ‖(B.value (packetRealSourcePath T t) l : ℂ)‖ ≤ C
      rw [Complex.norm_real]
      have : 0 ≤ K * (c₀ + 1) := by positivity
      dsimp only [C]
      linarith
    · have h := derivative c₀ c₀0.le (fun l a _ ha => A.ordinary_jet_bound i l a (ha.trans jet) t
        (PacketTest.real_mem_domain T cut) cut.le) a pos ha l
      have clock : Real.exp (-Real.exp t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le)
      have rest : 0 ≤ ‖u‖ + ρ := by positivity
      refine h.trans ?_
      dsimp only [C]
      have : K * (c₀ + Real.exp (-Real.exp t)) ≤ K * (c₀ + 1) := by gcongr
      linarith
  -- the working centre lies near the lower one at every height of the column
  have working {z' : ℂ} (same : z'.re = t) (unit : |z'.im| ≤ 1) :
      ‖branchTaylor B.value T (N - 1) z' - branchTaylor B.value T (J + 2) z'‖ ≤ C * N * |z'.im| ^ (J + 3) := by
    have h := branchTaylor_gap B.value T z' C (lo := J + 3) (hi := N) (by omega) deep unit C0.le (fun a ha l => by
      rw [same]
      exact jets a ((Finset.mem_Ico.mp ha).2.le.trans more) l)
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ C0.le) (by positivity))
    exact_mod_cast Nat.sub_le _ _
  have column' {z' : ℂ} (same : z'.re = t) : BranchColumn W.chart room B V₁ T z'.re := by
    rw [same]
    exact ⟨column.near.1, column.source, column.frame⟩
  -- the reads at the points of the column
  have readAt {sign : Bool} {j : Fin m} {z' : ℂ} (h : z' ∈ usablePacketBand T sign j) (up : 0 < signedHeight sign z')
      (same : z'.re = t) := read i sign j z' h up (by rw [same]; exact readyR) (by rw [same]; exact farther)
        (column' same)
  have centreClose : ‖branchTaylor B.value T (J + 2) z - branchTaylor B.value T (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) := by
    rw [sub_self, norm_zero]
    positivity
  have firstMark := (readAt hz upward rfl _ centreClose).1
  have widen : e * |z.im| ^ (J + 3) ≤ E * |z.im| ^ (J + 3) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine ⟨close.trans_le (min_le_left _ _), firstMark, ⟨jets, ?_⟩, fun weightLe powerLe x hx =>
    (readAt hz upward rfl x (hx.trans widen)).2.2 weightLe powerLe⟩
  -- the residual at the working centre
  let p := columnState T B.value (N - 1) sign t
  have firstBand : X.square.context.firstBand = W.chart.firstBand := by rw [X.context]; rfl
  have realLift : X.square.context.realLift = W.chart.realLift := by rw [X.context]; rfl
  have rooms (c : Fin q) : X.square.context.realDomain ⊆ (X.square.core c).realDomain := by
    rw [X.context, X.core_domain]
    exact subset_rfl
  obtain ⟨start, zero⟩ := CoreSquare.firstBand_start rooms room B T (PacketTest.real_mem_domain T cut)
    (T.path_backstep.trans_lt cut) column.source sign (N - 1)
  rw [firstBand, realLift, ← firstMark sign] at start zero
  have columnReads : ColumnReads (CoreSquare.ofSystem S) Q M (N * c₀ + drop) ε G (mark T.path.freeLog) sign t p := by
    intro v v0 j' band c'
    let z' := atHeight sign t v
    have same : z'.re = t := atHeight_re sign t v
    have height : signedHeight sign z' = v := signedHeight_atHeight sign t v
    have unit : |z'.im| ≤ 1 := (small band.1 same).trans (min_le_left _ _)
    have state : ‖branchTaylor B.value T (N - 1) z' - branchTaylor B.value T (J + 2) z'‖ ≤ E * |z'.im| ^ (J + 3) :=
      (working same unit).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left e0) (by positivity))
    obtain ⟨ρ', good, seam⟩ := (readAt band (by rw [height]; exact v0) same _ state).2.1 c'
    rw [same, height] at seam
    rw [same] at good
    exact ⟨ρ', good, fun high => (seam high).1⟩
  have heights (j' : Fin m) (v : ℝ) (h : atHeight sign t v ∈ (G.room sign j').collar) (a : ℕ) (ha : a ≤ N) :
      Real.exp (-drop * T.path.referenceLog j' t) ≤ L * v ^ a := by
    have same : (atHeight sign t v).re = t := atHeight_re sign t v
    have paid := collar i sign j' (atHeight sign t v) h (by rw [same]; exact readyH)
    rw [same, signedHeight_atHeight] at paid
    have v0 : 0 < v := (mul_pos c0 (Real.exp_pos _)).trans_le paid
    have unit : v ≤ 1 := by
      have h' := (small h.1 same).trans (min_le_left _ _)
      rw [abs_atHeight_im] at h'
      exact (le_abs_self v).trans h'
    have base : Real.exp (-w * T.path.referenceLog j' t) ≤ 1 / c * v := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ c0, mul_comm]
      exact paid
    calc
      _ = Real.exp (-w * T.path.referenceLog j' t) ^ N := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp only [drop]
        ring
      _ ≤ (1 / c * v) ^ N := pow_le_pow_left₀ (Real.exp_nonneg _) base _
      _ = L * v ^ N := by rw [mul_pow]
      _ ≤ L * v ^ a := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one v0.le unit ha) L0
  have height : atHeight sign t (signedHeight sign z) = z := atHeight_signedHeight sign z
  have value : signedHeight sign z = |z.im| := by
    have h := abs_atHeight_im sign t (signedHeight sign z)
    rw [height, abs_of_pos upward] at h
    exact h.symm
  have residual := columnResidual_le (S := CoreSquare.ofSystem S) (N := N) N1
    words Bc1 c₀0.le drop0 M0.le ε0.le (min_le_left _ _) L0 logs0 logOrder columnReads
    (columnHeights_open T sign t) (columnState_smooth T B.value (N - 1) sign t)
    (fun v _ j' h => columnHeights_of_room T h.1)
    (fun v _ j' h => curves i sign j' t v h.1 (by
      have h' := (small h.1 (atHeight_re sign t v)).trans (min_le_left _ _)
      rwa [abs_atHeight_im] at h') B.value C C0.le fun l a ha => jets a (by omega) l)
    heights W.chart.firstBand_zero (start N) (fun a ha => zero a (by omega)) upward
    (show atHeight sign t (signedHeight sign z) ∈ (G.room sign j).belowSide by rw [height]; exact hz)
  change ‖originalComparisonEquation P sign j (mark T.path.freeLog sign j)
    (T.input (atHeight sign t (signedHeight sign z)), branchTaylor B.value T (N - 1) (atHeight sign t (signedHeight sign z)))‖ ≤ _
    at residual
  rw [height, value] at residual
  have im0 : 0 < |z.im| := by rw [← value]; exact upward
  have unit : |z.im| ≤ 1 := (small hz.1 rfl).trans (min_le_left _ _)
  have strict : ‖originalComparisonEquation P sign j (mark T.path.freeLog sign j)
      (T.input z, branchTaylor B.value T (N - 1) z)‖ < slope * |z.im| ^ N := by
    refine residual.trans_lt (mul_lt_mul_of_pos_right ?_ (pow_pos im0 _))
    have bands : ((j.val * N : ℕ) : ℝ) ≤ ((m * N : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right N j.isLt.le
    have h := mul_le_mul_of_nonneg_right bands (show 0 ≤ κ₀ * (Bc ^ N * (ε * L)) by positivity)
    dsimp only [slope]
    linarith
  -- the tube around the lower centre
  let centre := branchTaylor B.value T (J + 2) z
  have fibre (x : ComplexSpace q) (hx : x ∈ closedBall centre (E * |z.im| ^ (J + 3))) :
      ‖x - branchTaylor B.value T (J + 2) z‖ ≤ E * |z.im| ^ (J + 3) := mem_closedBall_iff_norm.mp hx
  have represented (x : ComplexSpace q) (hx : x ∈ closedBall centre (E * |z.im| ^ (J + 3))) (l : Fin q) :
      ∃ ρ : RepresentativeAt ((P.equation l).raw sign ⟨j.castSucc, 0⟩) (mark T.path.freeLog sign j)
          (ordinaryGraphInput (T.input z) x),
        ∀ (a : Fin q) (imaginary : Bool),
          ‖complexIndependentJet [(Fin.castAdd k (Fin.natAdd n a), imaginary)]
              (((P.equation l).raw sign ⟨j.castSucc, 0⟩).value ρ.representative) (ordinaryGraphInput (T.input z) x) -
            complexIndependentJet [(Fin.castAdd k (Fin.natAdd n a), imaginary)]
              (ordinaryCoefficientExtension ((P.equation l).coefficient true 0).value) (ordinaryGraphInput (T.input z) x)‖ ≤ η := by
    obtain ⟨ρ', good, _⟩ := (readAt hz upward rfl x (fibre x hx)).2.1 l
    have paid (a : Fin q) (imaginary : Bool) := good.close [(Fin.castAdd k (Fin.natAdd n a), imaginary)]
      (words _ (by simpa using N1)) (by
        intro slot hs
        rw [List.mem_singleton.mp hs]
        exact (Fin.natAdd n a).isLt)
    have move : ∀ {K K' : PacketCore Tag F (n + q) (Fin.append b u)}, K = K' →
        (∃ ρ : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) (mark T.path.freeLog sign j)
            (ordinaryGraphInput (T.input z) x), ∀ (a : Fin q) (imaginary : Bool),
          ‖complexIndependentJet [(Fin.castAdd k (Fin.natAdd n a), imaginary)]
              ((K.raw sign ⟨j.castSucc, 0⟩).value ρ.representative) (ordinaryGraphInput (T.input z) x) -
            complexIndependentJet [(Fin.castAdd k (Fin.natAdd n a), imaginary)]
              (ordinaryCoefficientExtension (K.coefficient true 0).value) (ordinaryGraphInput (T.input z) x)‖ ≤ η) →
        ∃ ρ : RepresentativeAt (K'.raw sign ⟨j.castSucc, 0⟩) (mark T.path.freeLog sign j)
            (ordinaryGraphInput (T.input z) x), ∀ (a : Fin q) (imaginary : Bool),
          ‖complexIndependentJet [(Fin.castAdd k (Fin.natAdd n a), imaginary)]
              ((K'.raw sign ⟨j.castSucc, 0⟩).value ρ.representative) (ordinaryGraphInput (T.input z) x) -
            complexIndependentJet [(Fin.castAdd k (Fin.natAdd n a), imaginary)]
              (ordinaryCoefficientExtension (K'.coefficient true 0).value) (ordinaryGraphInput (T.input z) x)‖ ≤ η := by
      rintro K _ rfl h
      exact h
    exact move (S.equations l) ⟨ρ', fun a imaginary => (paid a imaginary).trans (min_le_right _ _)⟩
  have position (x : ComplexSpace q) (hx : x ∈ closedBall centre (E * |z.im| ^ (J + 3))) :
      (ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput (T.input z) x) ∈ ball (complexify (Fin.append b u)) r := by
    have tiny : (E + C * (J + 2) + |D₀| + 1) * |z.im| ≤ r / 4 := by
      have h := (small hz.1 rfl).trans (min_le_right _ _)
      rw [le_div_iff₀ denominator] at h
      linarith
    have split : E * |z.im| + C * (J + 2) * |z.im| + |D₀| * |z.im| + |z.im| ≤ r / 4 := by
      calc _ = (E + C * (J + 2) + |D₀| + 1) * |z.im| := by ring
        _ ≤ _ := tiny
    have p₁ : 0 ≤ E * |z.im| := by positivity
    have p₂ : 0 ≤ C * (J + 2) * |z.im| := by positivity
    have p₃ : 0 ≤ |D₀| * |z.im| := by positivity
    refine mem_ball_iff_norm.mpr ((pi_norm_lt_iff r0).mpr fun l => ?_)
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · have form : ((ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput (T.input z) x) -
          complexify (Fin.append b u)) (Fin.castAdd q l) = T.ordinary.value z l - (b l : ℂ) := by
        change ordinaryGraphInput (T.input z) x (Fin.castAdd k (Fin.castAdd q l)) - ((Fin.append b u (Fin.castAdd q l) : ℝ) : ℂ) = _
        simp only [ordinaryGraphInput, PacketTest.input, Fin.append_left]
      rw [form]
      have h₁ := (norm_le_pi_norm _ l).trans (drift i sign j z hz.1 cut.le unit)
      have h₂ := (norm_le_pi_norm _ l).trans_lt (mem_ball_iff_norm.mp column.near.2.2)
      simp only [Pi.sub_apply] at h₁ h₂
      have h₃ : ‖((T.ordinary.real_reference z.re l : ℝ) : ℂ) - (b l : ℂ)‖ < r / 4 := by
        rw [← Complex.ofReal_sub, Complex.norm_real]
        exact h₂
      have h₄ := norm_add_le (T.ordinary.value z l - (T.ordinary.real_reference z.re l : ℂ))
        ((T.ordinary.real_reference z.re l : ℂ) - (b l : ℂ))
      rw [sub_add_sub_cancel] at h₄
      have h₅ : D₀ * |z.im| ≤ |D₀| * |z.im| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      linarith
    · have form : ((ordinaryProjectionCLM (n + q) k) (ordinaryGraphInput (T.input z) x) -
          complexify (Fin.append b u)) (Fin.natAdd n l) = x l - (u l : ℂ) := by
        change ordinaryGraphInput (T.input z) x (Fin.castAdd k (Fin.natAdd n l)) - ((Fin.append b u (Fin.natAdd n l) : ℝ) : ℂ) = _
        simp only [ordinaryGraphInput, Fin.append_left, Fin.append_right]
      rw [form]
      have h₁ := (norm_le_pi_norm (x - centre) l).trans (fibre x hx)
      have h₂ := branchTaylor_gap B.value T z C (lo := 1) (hi := J + 3) one_pos (by omega) unit C0.le
        (fun a ha l => jets a (by have := (Finset.mem_Ico.mp ha).2; omega) l)
      have h₂ := (norm_le_pi_norm _ l).trans h₂
      have base : branchTaylor B.value T (1 - 1) z l = (B.value (packetRealSourcePath T t) l : ℂ) := by
        change realTaylor 0 _ z.re z.im = _
        simp [realTaylor, realJet, packetRealSourcePath, t]
      simp only [Pi.sub_apply, show J + 3 - 1 = J + 2 from rfl, pow_one] at h₁ h₂
      rw [base] at h₂
      have h₃ := (norm_le_pi_norm _ l).trans_lt (close.trans_le (min_le_right _ _))
      simp only [Pi.sub_apply] at h₃
      have h₄ : ‖(B.value (packetRealSourcePath T t) l : ℂ) - (u l : ℂ)‖ < r / 4 := by
        rw [← Complex.ofReal_sub, Complex.norm_real]
        exact h₃
      have power : |z.im| ^ (J + 3) ≤ |z.im| := pow_le_of_le_one (abs_nonneg _) unit (by omega)
      have h₅ : E * |z.im| ^ (J + 3) ≤ E * |z.im| := mul_le_mul_of_nonneg_left power E0
      have h₆ : C * ((J + 2 : ℕ) : ℝ) * |z.im| = C * (J + 2) * |z.im| := by
        push_cast
        ring
      rw [h₆] at h₂
      have h₇ := norm_add_le (x l - centre l) (centre l - (B.value (packetRealSourcePath T t) l : ℂ))
      rw [sub_add_sub_cancel] at h₇
      have h₈ := norm_add_le (x l - (B.value (packetRealSourcePath T t) l : ℂ))
        ((B.value (packetRealSourcePath T t) l : ℂ) - (u l : ℂ))
      rw [sub_add_sub_cancel] at h₈
      have h₉ : ‖centre l - (B.value (packetRealSourcePath T t) l : ℂ)‖ ≤ C * (J + 2) * |z.im| := h₂
      linarith
  obtain ⟨tube, chart, lift, source, linear, inside⟩ := fiberTube (P := P) (sign := sign) (band := j)
    (mark := mark T.path.freeLog sign j) (T.input z) centre (r := E * |z.im| ^ (J + 3)) (by positivity)
    ((limitingComplexJacobian (squareRealLinearization P)).restrictScalars ℝ)
    (fun x hx l => ⟨(represented x hx l).choose⟩) (fun x hx => by
      choose ρ' paid using fun l => represented x hx l
      exact margin ρ' (position x hx) paid)
  refine ⟨tube, chart, lift, source, linear, fun x hx => (inside x ?_).1, ?_⟩
  · refine mem_closedBall_iff_norm.mpr (hx.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · rw [(inside _ (mem_closedBall_iff_norm.mpr ((working rfl unit).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left e0) (by positivity))))).2]
    exact strict

/-- The comparison tubes around the branch from the reads of the equations at one word request, the margin of the
square within a radius and the jets of the branch in a neighbourhood.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–147`; `04-calculus.tex:46–77,663–709,795–939`. -/
theorem exists_branchTubes_at {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square) (B : RealOrdinaryBranch room.problem)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} {J : ℕ} (orders : order ≤ J)
    {N d : ℕ} (deep : J + 3 ≤ N) (more : N ≤ d) {ρ₀ : ℝ} (ρ₀0 : 0 < ρ₀) {weight₀ power₀ outer : ℝ} (β : ℝ)
    (held : Finset (Fin m)) {ceiling : Fin m → ℝ} (ceiling0 : ∀ j, 0 < ceiling j) {r η : ℝ} (r0 : 0 < r) (η0 : 0 < η)
    (margin : SquareMarginAt P r η) {V₁ : Set (Space n)} {side : ℝ} {join : Fin m → ℝ} {jets₁ : ℕ} {lead : ℝ}
    (join0 : ∀ j, 0 < join j ∧ (j ∈ held → 16 * ceiling j ≤ 16 * join j))
    (reads : BranchReadsIn X room B mark power
      (wordRequest m k (Fin.append b u) N β held fun j => mul_pos (by norm_num : (0 : ℝ) < 16) (ceiling0 j)) J weight₀ power₀ outer
      V₁ side join jets₁ lead)
    {V₂ : Set (Space n)} {jets₂ : ℕ} (branch : X.square.BranchTestJetsIn room B d V₂ jets₂ (min ρ₀ (r / 4))) :
    BranchTubesIn X room B mark power J N d ρ₀ weight₀ power₀ outer β (V₁ ∩ (V₂ ∩ ball b (r / 4))) side join
      (max (max jets₁ jets₂) d) lead := by
  intro R ι A weight joins jet taylor back angular tuned explicit slowA floor control inner less powers
  have parts {x : ℕ} (h : max (max jets₁ jets₂) d ≤ x) : jets₁ ≤ x ∧ jets₂ ≤ x ∧ d ≤ x :=
    ⟨((le_max_left _ _).trans (le_max_left _ _)).trans h, ((le_max_right _ _).trans (le_max_left _ _)).trans h,
      (le_max_right _ _).trans h⟩
  exact exists_branchTubesForFamily X room B deep more ρ₀0 r0 η0 margin
    (fun _ short => mem_wordRequest short) branch A (parts jet).2.1 (parts taylor).2.1 (parts jet).2.2 (parts taylor).2.2
    tuned (reads A weight joins (parts jet).1 (parts taylor).1
      (back.trans_lt ((lt_add_one β).trans_le (le_max_right _ _))) angular tuned explicit slowA floor control inner less powers)

/-- The equations of a square form comparison tubes around the branch at all far targets of a tuned family, with one
lead for every backstep and every join ceilings below a cap: the word requests through one order form one class.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–147,191–204`; `04-calculus.tex:46–77,663–709,795–939`. -/
theorem exists_branchTubes {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    {power : ℝ} (leads : ∀ c, ChartReadLeads (S.tuple.core c) W.chart power mark) (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem)
    {order : ℕ} (serve : ServesFrame W.chart mark order power) {J : ℕ} (orders : order ≤ J)
    {N d : ℕ} (deep : J + 3 ≤ N) (more : N ≤ d) {ρ₀ : ℝ} (ρ₀0 : 0 < ρ₀) (sharp : 7 ≤ order) {weight₀ power₀ outer : ℝ}
    (weight0 : 0 ≤ weight₀) (strict : outer < power₀) (top : power₀ ≤ 4) (lowPower : 2 ≤ power₀)
    (held : Finset (Fin m)) :
    ∃ cap : Fin m → ℝ, (∀ j, 0 < cap j) ∧ ∃ lead : ℝ, 0 ≤ lead ∧ ∀ (β : ℝ) {ceiling : Fin m → ℝ}
    (ceiling0 : ∀ j, 0 < ceiling j), (∀ j, 4 * ceiling j ≤ cap j) →
    ∃ (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ), IsOpen V ∧ b ∈ V ∧
      (∀ j, 0 < join j ∧ (j ∈ held → ceiling j ≤ join j)) ∧
      BranchTubesIn X room B mark power J N d ρ₀ weight₀ power₀ outer β V side join jets lead := by
  classical
  obtain ⟨r, η, r0, η0, margin⟩ := squareMargin P
  let Q₀ := wordRequest m k (Fin.append b u) 0 0 held fun _ => (one_pos : (0 : ℝ) < 1)
  obtain ⟨cap, cap0, readsAll⟩ := exists_branchReads X leads anchors room B serve orders Q₀
    (fun U hU => absurd hU (List.not_mem_nil)) (branchWordOrderBound m k (Fin.append b u) N) sharp weight0 strict top lowPower
  -- one lead for the class of the word requests through the order
  obtain ⟨lead, lead0, readsQ⟩ := readsAll (wordRequest m k (Fin.append b u) N 0 held fun _ => (one_pos : (0 : ℝ) < 1))
    (wordRequest_keeps (Nat.zero_le N) _ _) (wordRequest_ordersBelow _)
  refine ⟨fun j => cap j / 4, fun j => div_pos (cap0 j) four_pos, lead, lead0, fun β ceiling ceiling0 capped => ?_⟩
  obtain ⟨V₁, side, join, jets₁, openV₁, inV₁, join0, reads⟩ := readsQ _
    (wordRequest_sameBeforeCeiling 0 β held _ fun j => mul_pos (by norm_num : (0 : ℝ) < 16) (ceiling0 j))
    (fun j => by have h : 4 * ceiling j ≤ cap j / 4 := capped j; show 16 * ceiling j ≤ cap j; linarith)
    (wordRequest_gaps _)
  have region : farFree F X.level ⊆ X.square.context.freeDomain := by rw [X.context]; exact subset_rfl
  obtain ⟨V₂, jets₂, openV₂, inV₂, branch⟩ := X.square.branchTestJets X.reads anchors X.level_nonneg region room B d
    (lt_min ρ₀0 (by positivity) : (0 : ℝ) < min ρ₀ (r / 4))
  exact ⟨V₁ ∩ (V₂ ∩ ball b (r / 4)), side, join, _, openV₁.inter (openV₂.inter isOpen_ball),
    ⟨inV₁, inV₂, mem_ball_self (by positivity)⟩,
    fun j => ⟨(join0 j).1, fun h => le_of_mul_le_mul_left ((join0 j).2 h) (by norm_num : (0 : ℝ) < 16)⟩,
    (exists_branchTubes_at X anchors room B orders deep more ρ₀0 β held ceiling0 r0 η0 margin join0 reads branch)⟩

/-- Over a square read in one room up to each order and a chart which serves every request in one neighbourhood with
the starts of the trials and one lead per class, with angular laws of one room, the equations form comparison tubes
around the branch, below one cap of the join ceilings fixed before the orders and a floor of the ceilings of the service,
for each bound of the orders in one neighbourhood for every order up to the bound, with one lead for every backstep.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–147,191–204`; `04-calculus.tex:46–77,663–709,795–939`. -/
theorem exists_roomBranchTubes {S : RealSquarePacketSystem P} {W : WideChart S.context} (X : WideSquare S W)
    (oneRoom : X.square.OneRoomReads) (anchors : PacketRegimeWitness C₀) (room : CoreRoom X.square)
    (B : RealOrdinaryBranch room.problem) {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    {near₀ : Set (ComplexSpace (n + q))}
    (serves : OrderJetCeilings (JointGrowth.ServesStartsLed W.chart mark order power near₀))
    (opened₀ : IsOpen near₀) (inside₀ : complexify (Fin.append b u) ∈ near₀)
    (leads : ∀ c, RoomReadLeads (S.tuple.core c) W.chart power mark) {ρ₀ : ℝ} (ρ₀0 : 0 < ρ₀) (sharp : 7 ≤ order)
    {weight₀ power₀ outer : ℝ} (weight0 : 0 ≤ weight₀) (strict : outer < power₀) (top : power₀ ≤ 4)
    (lowPower : 2 ≤ power₀) (held : Finset (Fin m)) {floor : Fin m → ℝ} (floor0 : ∀ j, 0 < floor j)
    (floorServes : ∀ T : ℕ, ∃ jets : ℕ, ∀ Wf : PacketRequest m (n + q) k (Fin.append b u), Wf.jetOrder ≤ T →
      Wf.taylorOrder ≤ T → (∀ j, Wf.maximumJoinEpsilon j ≤ floor j) →
      JointGrowth.ServesStartsLed W.chart mark order power near₀ jets Wf) :
    ∃ cap : Fin m → ℝ, (∀ j, 0 < cap j) ∧
    ∀ T : ℕ, ∃ V : Set (Space n), IsOpen V ∧ b ∈ V ∧ ∀ {J N d : ℕ}, order ≤ J → J + 3 ≤ N → N ≤ d → d ≤ T →
      ∃ jets : ℕ, ∃ lead : ℝ, 0 ≤ lead ∧ ∀ (β : ℝ)
      {ceiling : Fin m → ℝ} (ceiling0 : ∀ j, 0 < ceiling j), (∀ j, 4 * ceiling j ≤ cap j) →
      ∃ (side : ℝ) (join : Fin m → ℝ), (∀ j, 0 < join j ∧ (j ∈ held → ceiling j ≤ join j)) ∧
      BranchTubesIn X room B mark power J N d ρ₀ weight₀ power₀ outer β V side join jets lead := by
  classical
  obtain ⟨r, η, r0, η0, margin⟩ := squareMargin P
  let Q₀ := wordRequest m k (Fin.append b u) 0 0 held fun _ => (one_pos : (0 : ℝ) < 1)
  have region : farFree F X.level ⊆ X.square.context.freeDomain := by rw [X.context]; exact subset_rfl
  obtain ⟨cap, cap0, readsAllT⟩ := exists_roomBranchReads X oneRoom anchors room B serves opened₀ inside₀ leads Q₀
    (fun U hU => absurd hU (List.not_mem_nil)) sharp weight0 strict top lowPower floor0 floorServes
  refine ⟨fun j => cap j / 4, fun j => div_pos (cap0 j) four_pos, fun T => ?_⟩
  obtain ⟨V₁, openV₁, inV₁, readsAll⟩ := readsAllT (branchWordOrderBound m k (Fin.append b u) T)
  obtain ⟨V₂, openV₂, inV₂, every⟩ := X.square.roomBranchTestJets oneRoom anchors X.level_nonneg region room B
    (lt_min ρ₀0 (by positivity) : (0 : ℝ) < min ρ₀ (r / 4)) T
  refine ⟨V₁ ∩ (V₂ ∩ ball b (r / 4)), openV₁.inter (openV₂.inter isOpen_ball),
    ⟨inV₁, inV₂, mem_ball_self (by positivity)⟩, fun {J N d} orders deep more belowT => ?_⟩
  have topBound : T ≤ branchWordOrderBound m k (Fin.append b u) T := le_max_left _ _
  have bound : branchWordOrderBound m k (Fin.append b u) N ≤ branchWordOrderBound m k (Fin.append b u) T :=
    max_le_max (by omega) le_rfl
  obtain ⟨jets₁, readsT⟩ := readsAll J orders (by omega)
  obtain ⟨jets₂, branch⟩ := every d belowT
  have words := wordRequest_ordersBelow (m := m) (k := k) (c := Fin.append b u) (N := N) (β := 0) (held := held)
    fun _ => (one_pos : (0 : ℝ) < 1)
  -- one lead for the class of the word requests through the order
  obtain ⟨lead, lead0, readsQ⟩ := readsT (wordRequest m k (Fin.append b u) N 0 held fun _ => (one_pos : (0 : ℝ) < 1))
    (wordRequest_keeps (Nat.zero_le N) _ _)
    ⟨words.1.trans bound, words.2.1.trans bound, fun w hw => (words.2.2 w hw).trans bound⟩
  refine ⟨max (max jets₁ jets₂) d, lead, lead0, fun β ceiling ceiling0 capped => ?_⟩
  obtain ⟨side, join, join0, reads⟩ := readsQ _
    (wordRequest_sameBeforeCeiling 0 β held _ fun j => mul_pos (by norm_num : (0 : ℝ) < 16) (ceiling0 j))
    (fun j => by have h : 4 * ceiling j ≤ cap j / 4 := capped j; show 16 * ceiling j ≤ cap j; linarith)
    (wordRequest_gaps _)
  exact ⟨side, join,
    fun j => ⟨(join0 j).1, fun h => le_of_mul_le_mul_left ((join0 j).2 h) (by norm_num : (0 : ℝ) < 16)⟩,
    (exists_branchTubes_at X anchors room B orders deep more ρ₀0 β held ceiling0 r0 η0 margin join0 reads branch)⟩

#print axioms wordRequest_gaps
#print axioms wordRequest_ordersBelow
#print axioms wordRequest_keeps
#print axioms exists_branchTubesForFamily
#print axioms exists_branchTubes_at
#print axioms wordRequest_sameBeforeCeiling
#print axioms exists_branchTubes
#print axioms exists_roomBranchTubes

end Hilbert16.CleanRoom
