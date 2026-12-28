import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CutoffLosses
import Hilbert16.CleanRoom.Calculus.DefectSources
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.MarkEvaluation
import Hilbert16.CleanRoom.Calculus.MemberPoints
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PointBounds
import Hilbert16.CleanRoom.Calculus.PointReply
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.ServedTransitions
import Hilbert16.CleanRoom.Calculus.SolvedBandBounds
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedJoins
import Hilbert16.CleanRoom.Calculus.SolvedMemberBounds
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.OrdinaryPacketPackages.Sharp.Core
import Hilbert16.OrdinaryPacketPackages.Sharp.Logistic
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.PrefixSupport
/-! # The estimates of a solved member at the marks of the free paths

The sheets of the graph are read on the bands at the marks of the free paths, and two adjacent sheets at these marks serve the
requested transitions and the joins of the backgrounds on the owning fringes. Where the solved functions have the same germs at the
lifts of an evaluation and at the marks, the evaluated solved member has its estimates at points, up to the safe columns, and its
transitions with the canonical truncations, at one threshold. The old items come first, then for every number of derivatives the
finitely many demands at them.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–158,280–306,494–537,905–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

section Core

variable (D : PullRoom G) {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool)
  (hC : clean = true → C.tree.array.IsPositive)
  (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
  (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y))
  (tag : G.Lift) (direction : Fin (n + k)) (lists : ItemDomainLists m n b)

local notation "solved" => listedCore (seriesCore G D path C clean hC inside marks) tag direction lists

variable {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}

/-- The evaluation of a solved member has the determinations of its seed. -/
theorem solvedEvaluation_lift (seed : ∀ i, PacketFlagEvaluation solved (A.test i)) (last : ι → Bool → G.Lift) {H : RateThreshold m}
    (common : CommonFar A H) (marked : ∀ i (z : ℂ), (A.test i).InWindow H z.re → MarkedAt solved (A.test i) (seed i).lift (last i) z)
    (i : ι) : (solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked i).lift = (seed i).lift := rfl

/-- The global cutoff of the evaluation of a solved member has the jets of the cutoff of its seed. -/
theorem solvedEvaluation_cutoff (seed : ∀ i, PacketFlagEvaluation solved (A.test i)) (last : ι → Bool → G.Lift) {H : RateThreshold m}
    (common : CommonFar A H) (marked : ∀ i (z : ℂ), (A.test i).InWindow H z.re → MarkedAt solved (A.test i) (seed i).lift (last i) z)
    (i : ι) (c : (solved).Cutoff) (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (hz : z ∈ (seed i).cutoffDomain c) :
    ((solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked i).cutoff c).jet word z =
      ((seed i).cutoff c).jet word z :=
  (Hilbert16.OrdinaryPacketPackages.sigmoid_jet_eq ((seed i).cutoff c) hz word).symm

/-- The global cutoff of the evaluation of a solved member is live. -/
theorem solvedEvaluation_live (seed : ∀ i, PacketFlagEvaluation solved (A.test i)) (last : ι → Bool → G.Lift) {H : RateThreshold m}
    (common : CommonFar A H) (marked : ∀ i (z : ℂ), (A.test i).InWindow H z.re → MarkedAt solved (A.test i) (seed i).lift (last i) z)
    (i : ι) (c : (solved).Cutoff) : Live (solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked i) c :=
  fun z => ⟨trivial, (direction, false), Hilbert16.OrdinaryPacketPackages.complexIndependentJet_sigmoidCutoff_ne direction _⟩

variable (W) in
/-- The requested derivatives of the global cutoff of the evaluations of a solved member are bounded. -/
theorem exists_solvedEvaluation_rules : ∃ M : ℝ, ∀ {ι : Type} {A : ControlledPacketTests F b W ι}
    (seed : ∀ i, PacketFlagEvaluation solved (A.test i)) (last : ι → Bool → G.Lift) {H : RateThreshold m} (common : CommonFar A H)
    (marked : ∀ i (z : ℂ), (A.test i).InWindow H z.re → MarkedAt solved (A.test i) (seed i).lift (last i) z) (i : ι) (c : (solved).Cutoff) (z : ℂ),
    z ∈ (solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked i).cutoffDomain c →
    ∀ w ∈ W.derivatives, ‖((solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked i).cutoff c).jet w z‖ ≤ M := by
  have bound : ∀ ws : List (List (ComplexDerivativeSlot (n + k))), ∃ M : ℝ, ∀ w ∈ ws, ∀ x,
      ‖complexIndependentJet w (Hilbert16.OrdinaryPacketPackages.sigmoidCutoff direction) x‖ ≤ M := by
    intro ws
    induction ws with
    | nil => exact ⟨0, fun w hw => by simp at hw⟩
    | cons w ws ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨M', -, hM'⟩ := Hilbert16.OrdinaryPacketPackages.norm_complexIndependentJet_sigmoidCutoff_le direction w
      refine ⟨max M M', fun w' hw' x => ?_⟩
      rcases List.mem_cons.mp hw' with rfl | h
      · exact (hM' x).trans (le_max_right _ _)
      · exact (hM w' h x).trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := bound W.derivatives.toList
  exact ⟨M, fun seed last H common marked i c z _ w hw => hM w (Finset.mem_toList.mpr hw) _⟩

/-- The estimates of an evaluated solved member from the sheets read and served at the marks of the free paths.
The kept old items and the fringe rate come before the derivative bound and the item domains of the solved core.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–158,280–306,494–537,905–1105`. -/
theorem exists_member_estimates_lists (logs : ∀ sign j, C.logarithm sign j j = S.context.logarithm sign j j) {gain c : ℝ} (gain0 : 0 < gain)
    (c0 : 0 < c) (low : ∀ sign (j : Fin m), ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g) :
    ∃ (keptJ : Finset (OldItem m q)) (kept : TransitionRequest m → Finset (OldItem m q)),
      (MemberTransitionPrefixes kept ∧ ∀ t, kept t = kept { t with budget := (⌈t.budget⌉₊ : ℝ) }) ∧
      ∃ β : ℝ, 0 < β ∧ ∀ N : ℕ,
      ∃ (XJ : Finset (Demand m n k q)) (X : TransitionRequest m → Finset (Demand m n k q)),
        (∀ d ∈ XJ, d.Within keptJ) ∧ (∀ t, ∀ d ∈ X t, d.Within (kept t)) ∧
        ∀ (lists : ItemDomainLists m n b) (W : PacketRequest m n k b), (∀ w ∈ W.derivatives, w.length ≤ N) → ∀ (ι : Type) (A : ControlledPacketTests F b W ι),
          A.InAngularRooms → m + 3 ≤ W.taylorOrder → ∀ {Y Y' : Finset (Bool × PacketLabel m)},
          TransitionLabels D path C clean hC inside marks tag direction lists W Y Y' → LabelsOf W Y Y' →
          ∀ {t t' : Finset (OldItem m q)} {N' : ℕ} {K p M : ℝ}, 0 < K → 0 < p →
          (∀ y ∈ Y, coverItems (contextSymbols S) C.toPacketAtlas clean hC y.1 y.2 ⊆ t) →
          (∀ l, ∀ y ∈ Y', coverItems (contextSymbols S) (C.backgroundAtlas l) true (fun _ => C.background_positive l) y.1 y.2 ⊆ t') →
          LabelsGrow C.toPacketAtlas clean hC G c Y t N N' →
          (∀ l, LabelsGrow (C.backgroundAtlas l) true (fun _ => C.background_positive l) G c Y' t' N N') →
          (∀ l sign (j : Fin m) (D' : Set ℂ) (input : ℂ → ComplexSpace (n + k))
            (V : LiftedEvaluation (((listedCore (seriesCore G D path C clean hC inside marks) tag direction lists)).background sign j l) D' input) (z : ℂ), z ∈ D' → ∀ K mass : ℝ, 0 < K →
              SheetRead (contextSymbols S) (C.backgroundAtlas l) true {.raw .main 0} N' c K K mass sign j.castSucc V.lift (input z) →
                ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → ‖V.jet w z‖ ≤ Real.exp (bandConstant N' K)) →
          (∀ E : ∀ i, PacketEvaluation (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) (A.test i), TerminalBounded E M) →
          ∀ (seed : ∀ i, PacketFlagEvaluation (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) (A.test i)) (last : ι → Bool → G.Lift) {H : RateThreshold m} (common : CommonFar A H)
            (pmark : ι → Bool → Fin m → G.Lift), (∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).belowSide →
              H.Ready (A.test i).path z.re → SameGerms (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) sign j ((seed i).lift sign j) (pmark i sign j) ((A.test i).input z) ∧
                SameGerms (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) sign j (pmark i sign j) ((seed i).lift sign j) ((A.test i).input z)) →
          BandsRead C.toPacketAtlas clean A pmark t N' H c K (bandSize A K) (bandMass A K p) →
          (∀ l, BandsRead (C.backgroundAtlas l) true A pmark t' N' H c K (bandSize A K) (bandMass A K p)) →
          (∀ l, BandsRead (C.backgroundAtlas l) true A pmark {.raw .main 0} N' H c K (fun _ _ _ _ => K) (bandMass A K p)) →
          (∀ i, TerminalCovered D path C clean hC inside marks tag direction lists (A.test i) (last i) Y Y' H) →
          (∀ sign (j : Fin m), j.val + 1 < m → ∀ i z, z ∈ ((A.test i).geometry.room sign j).fringe → H.Ready (A.test i).path z.re →
            ∀ l, ServedPoint (contextSymbols S) (C.backgroundAtlas l) true gain c XJ sign j (pmark i sign j)
              (nextMark (pmark i) (last i) sign j) ((A.test i).input z)) →
          (∀ t ∈ W.transitions, FringeServed C clean A pmark last H gain c (X t) t.sign t.band) →
          ∀ (cuts : WorkingCuts (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) W),
            (∀ t ht, cuts.truncation t ht = sourcePrefixTruncation ((listedCore (seriesCore G D path C clean hC inside marks) tag direction lists)).tree t.sign t.band t.prefixValues t.budget) →
            (∀ l sign j t ht matchAt, cuts.backgroundTruncation l sign j t ht matchAt =
              sourcePrefixTruncation (((listedCore (seriesCore G D path C clean hC inside marks) tag direction lists)).backgroundAtlas l).tree sign j 0 t.budget) →
            ∃ (marked : ∀ i (z : ℂ), (A.test i).InWindow H z.re → MarkedAt (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) (A.test i) (seed i).lift (last i) z)
              (H' : RateThreshold m) (c' joinPrecision : ℝ), (∀ i u, H'.Ready (A.test i).path u → H.Ready (A.test i).path u) ∧
              CommonFar A H' ∧ 1 ≤ c' ∧ 0 < joinPrecision ∧
              MemberBounds (solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked) H' c' (min (p / 2) β) joinPrecision ∧
              ∀ c₁, 1 ≤ c₁ → PointTransitions A
                (solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked) H' c₁ cuts := by
  obtain ⟨β, keptJ, β0, joinStage⟩ := exists_join_demands_lists D path C clean hC inside marks tag direction logs gain0 c0 low
  obtain ⟨kept, ceil, transStage⟩ := exists_member_transitions_lists D path C clean hC inside marks tag direction logs gain0 c0 low
  refine ⟨keptJ, kept, ceil, β, β0, fun N => ?_⟩
  obtain ⟨XJ, withinJ, joinBound⟩ := joinStage N
  obtain ⟨X, within, trans⟩ := transStage N
  refine ⟨XJ, X, withinJ, within, fun lists W words ι A rooms order Y Y' tlabels labels t t' N' K p M K0 p0 cover cover' grow grow' flat
    termBound seed last H common pmark germs main back bounded terminal joinsServed nodes cuts mainCuts backCuts => ?_⟩
  obtain ⟨marked, L, c', c'0, bands⟩ := exists_band_estimates D path C clean hC inside marks tag direction lists c0 cover cover' grow grow'
    flat labels words rooms order seed last common K0 p0 pmark germs main back bounded terminal
  let H₁ : RateThreshold m := ⟨H.comparisons ++ (farThreshold m L).comparisons⟩
  have toH {i : ι} {x : ℝ} (h : H₁.Ready (A.test i).path x) : H.Ready (A.test i).path x :=
    ((RateThreshold.ready_append H (farThreshold m L)).mp h).1
  have joins : ∀ i l sign (j : Fin m) (h : j.val + 1 < m) z, z ∈ ((A.test i).geometry.room sign j).fringe →
      H₁.Ready (A.test i).path z.re → ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        ‖((solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked i).background sign j l).jet w z -
          ((solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked i).background sign
            ⟨j.val + 1, h⟩ l).jet w z‖ ≤ Real.exp (-β * (((A.test i).geometry.determination sign j).scale j z).re) := by
    intro i l sign j h z hz ready w hw
    have ready' := toH ready
    have here : z ∈ ((A.test i).geometry.room sign j).belowSide := BandRoom.fringe_subset_belowSide _ hz
    have same := germsServed_of_marks (last := last i) (germs i sign j z here ready').1
      fun h => (germs i sign ⟨j.val + 1, h⟩ z (fringe_below_next (A.test i) h hz) ready').1
    exact joinBound lists W (A.test i) _ l sign j h z hz _ _ same (joinsServed sign j h i z hz ready' l) w hw
  obtain ⟨L₂, c'', joinPrecision, -, one, joinPositive, member⟩ :=
    BandEstimates.memberWithPrecisions D path C clean hC inside marks tag direction lists bands rooms (half_pos p0) c'0 β0 (fun w => w.length ≤ N) (Nat.zero_le _) words
    joins (termBound _)
  let H₂ : RateThreshold m := ⟨H₁.comparisons ++ (farThreshold m L₂).comparisons⟩
  have toH₁ {i : ι} {x : ℝ} (h : H₂.Ready (A.test i).path x) : H₁.Ready (A.test i).path x :=
    ((RateThreshold.ready_append H₁ (farThreshold m L₂)).mp h).1
  refine ⟨marked, H₂, c'', joinPrecision, fun i x h => toH (toH₁ h), (common.append (farThreshold_common _ L)).append (farThreshold_common _ L₂),
    one, joinPositive, member, fun c₁ one₁ => ?_⟩
  exact trans lists W words ι A tlabels cover cover' seed last common marked (fun i x h => toH (toH₁ h)) pmark germs main back terminal nodes
    cuts mainCuts backCuts c₁ one₁

/-- The estimates of an evaluated solved member from the sheets read and served at the marks of the free paths.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–158,280–306,494–537,905–1105`. -/
theorem exists_member_estimates (logs : ∀ sign j, C.logarithm sign j j = S.context.logarithm sign j j) {gain c : ℝ} (gain0 : 0 < gain)
    (c0 : 0 < c) (low : ∀ sign (j : Fin m), ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g) :
    ∃ (keptJ : Finset (OldItem m q)) (kept : TransitionRequest m → Finset (OldItem m q)),
      ∃ β : ℝ, 0 < β ∧ ∀ N : ℕ,
      ∃ (XJ : Finset (Demand m n k q)) (X : TransitionRequest m → Finset (Demand m n k q)),
        (∀ d ∈ XJ, d.Within keptJ) ∧ (∀ t, ∀ d ∈ X t, d.Within (kept t)) ∧
        ∀ (W : PacketRequest m n k b), (∀ w ∈ W.derivatives, w.length ≤ N) → ∀ (ι : Type) (A : ControlledPacketTests F b W ι),
          A.InAngularRooms → m + 3 ≤ W.taylorOrder → ∀ {Y Y' : Finset (Bool × PacketLabel m)},
          TransitionLabels D path C clean hC inside marks tag direction lists W Y Y' → LabelsOf W Y Y' →
          ∀ {t t' : Finset (OldItem m q)} {N' : ℕ} {K p M : ℝ}, 0 < K → 0 < p →
          (∀ y ∈ Y, coverItems (contextSymbols S) C.toPacketAtlas clean hC y.1 y.2 ⊆ t) →
          (∀ l, ∀ y ∈ Y', coverItems (contextSymbols S) (C.backgroundAtlas l) true (fun _ => C.background_positive l) y.1 y.2 ⊆ t') →
          LabelsGrow C.toPacketAtlas clean hC G c Y t N N' →
          (∀ l, LabelsGrow (C.backgroundAtlas l) true (fun _ => C.background_positive l) G c Y' t' N N') →
          (∀ l sign (j : Fin m) (D' : Set ℂ) (input : ℂ → ComplexSpace (n + k))
            (V : LiftedEvaluation ((solved).background sign j l) D' input) (z : ℂ), z ∈ D' → ∀ K mass : ℝ, 0 < K →
              SheetRead (contextSymbols S) (C.backgroundAtlas l) true {.raw .main 0} N' c K K mass sign j.castSucc V.lift (input z) →
                ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → ‖V.jet w z‖ ≤ Real.exp (bandConstant N' K)) →
          (∀ E : ∀ i, PacketEvaluation solved (A.test i), TerminalBounded E M) →
          ∀ (seed : ∀ i, PacketFlagEvaluation solved (A.test i)) (last : ι → Bool → G.Lift) {H : RateThreshold m} (common : CommonFar A H)
            (pmark : ι → Bool → Fin m → G.Lift), (∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).belowSide →
              H.Ready (A.test i).path z.re → SameGerms solved sign j ((seed i).lift sign j) (pmark i sign j) ((A.test i).input z) ∧
                SameGerms solved sign j (pmark i sign j) ((seed i).lift sign j) ((A.test i).input z)) →
          BandsRead C.toPacketAtlas clean A pmark t N' H c K (bandSize A K) (bandMass A K p) →
          (∀ l, BandsRead (C.backgroundAtlas l) true A pmark t' N' H c K (bandSize A K) (bandMass A K p)) →
          (∀ l, BandsRead (C.backgroundAtlas l) true A pmark {.raw .main 0} N' H c K (fun _ _ _ _ => K) (bandMass A K p)) →
          (∀ i, TerminalCovered D path C clean hC inside marks tag direction lists (A.test i) (last i) Y Y' H) →
          (∀ sign (j : Fin m), j.val + 1 < m → ∀ i z, z ∈ ((A.test i).geometry.room sign j).fringe → H.Ready (A.test i).path z.re →
            ∀ l, ServedPoint (contextSymbols S) (C.backgroundAtlas l) true gain c XJ sign j (pmark i sign j)
              (nextMark (pmark i) (last i) sign j) ((A.test i).input z)) →
          (∀ t ∈ W.transitions, FringeServed C clean A pmark last H gain c (X t) t.sign t.band) →
          ∀ (cuts : WorkingCuts solved W),
            (∀ t ht, cuts.truncation t ht = sourcePrefixTruncation (solved).tree t.sign t.band t.prefixValues t.budget) →
            (∀ l sign j t ht matchAt, cuts.backgroundTruncation l sign j t ht matchAt =
              sourcePrefixTruncation ((solved).backgroundAtlas l).tree sign j 0 t.budget) →
            ∃ (marked : ∀ i (z : ℂ), (A.test i).InWindow H z.re → MarkedAt solved (A.test i) (seed i).lift (last i) z)
              (H' : RateThreshold m) (c' joinPrecision : ℝ), (∀ i u, H'.Ready (A.test i).path u → H.Ready (A.test i).path u) ∧
              CommonFar A H' ∧ 1 ≤ c' ∧ 0 < joinPrecision ∧
              MemberBounds (solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked) H' c' (min (p / 2) β) joinPrecision ∧
              ∀ c₁, 1 ≤ c₁ → PointTransitions A
                (solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked) H' c₁ cuts := by
  obtain ⟨keptJ, kept, -, β, β0, stage⟩ := exists_member_estimates_lists D path C clean hC inside marks tag direction logs gain0 c0 low
  exact ⟨keptJ, kept, β, β0, fun N => by obtain ⟨XJ, X, withinJ, within, h⟩ := stage N; exact ⟨XJ, X, withinJ, within, h lists⟩⟩

end Core

section List

variable {ι : Type} {v : ℕ}

/-- Transitions at a weaker threshold and a smaller constant hold at a stronger threshold and a larger constant. -/
theorem _root_.Hilbert16.CleanRoom.ScaleLoss.PointTransitions.mono {K : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation K (A.test i)} {H H' : RateThreshold m} {c c' : ℝ}
    {cuts : WorkingCuts K R} (h : PointTransitions A E H c cuts) (weaker : ∀ i u, H'.Ready (A.test i).path u → H.Ready (A.test i).path u)
    (le : c ≤ c') : PointTransitions A E H' c' cuts :=
  ⟨fun H'' c'' w le' => h.main H'' c'' (fun i u r => weaker i u (w i u r)) (le.trans le'),
    fun H'' c'' w le' => h.background H'' c'' (fun i u r => weaker i u (w i u r)) (le.trans le'),
    fun H'' c'' w le' => h.label H'' c'' (fun i u r => weaker i u (w i u r)) (le.trans le')⟩

/-- The joint reply at a supplied common band precision, with each
member's collar precision and the common safe columns.
Source: `03-separation.tex:78–205`; `04-calculus.tex:90–158,417–429`. -/
theorem listReplyWithin_of_members_withPrecisions {C : PacketCore Tag F n b} {W : ListRequest m n k v b} {A : ControlledPacketTests F b W.controls ι}
    {L : Fin v → FrameAtom C} {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {G : Fin v → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    {width : ℝ} (rooms : A.InAngularRooms) (order : m + 3 ≤ W.controls.taylorOrder)
    (E : ∀ e i, PacketEvaluation (L e).core ((A.withItems (W.items e)).test i))
    (lifts : ∀ e i, (E e i).lift = (seed e i).lift)
    (agree : ∀ e i c word z, z ∈ (E e i).cutoffDomain c → z ∈ (seed e i).cutoffDomain c →
      ((E e i).cutoff c).jet word z = ((seed e i).cutoff c).jet word z)
    {H : Fin v → RateThreshold m} {c p joinPrecision : Fin v → ℝ} (commonH : ∀ e, CommonFar A (H e))
    (c0 : ∀ e, 0 ≤ c e) {floor : ℝ} (floorPositive : 0 < floor) (floorLe : ∀ e, floor ≤ p e)
    (joinPositive : ∀ e, 0 < joinPrecision e)
    (members : ∀ e, MemberBounds (E e) (H e) (c e) (p e) (joinPrecision e))
    {c₁ : ℝ} (transitions : ∀ e, PointTransitions (A.withItems (W.items e)) (E e) (H e) c₁ (cuts e))
    {Hc : RateThreshold m} {cc : ℝ} (commonC : CommonFar A Hc)
    (columns : ∀ i a, (A.test i).geometry.commonStart < a →
      (∀ u ∈ Icc a (a + W.controls.safeIntervalLength), Hc.Ready (A.test i).path u) →
        ∃ u ∈ Icc a (a + W.controls.safeIntervalLength), ∀ e, SafeColumn (E e i) Hc cc u)
    (rule : ∀ e, (L e).core.Cutoff) (live : ∀ e i, Live (E e i) (rule e)) {M : ℝ}
    (rules : ∀ e i c z, z ∈ (E e i).cutoffDomain c → ∀ w ∈ (W.items e).derivatives, ‖((E e i).cutoff c).jet w z‖ ≤ M)
    (growth : ∀ e Q, Q.Refines (W.member e) → PacketLabelGrowth (A.withItems (W.items e)) (E e) Q (G e Q))
    {far : RateThreshold m} (common : CommonFar A far)
    (good : ∀ e i (u : ℝ), (A.test i).geometry.commonStart < u → ForwardTarget A far i u →
      GoodWindows (A.test i) W.controls.collarWindowConstant
        (Icc (u - width) (u + width))
        (packetRealSourcePath (A.test i)) (Good (seed e i).lift) u → SafeColumn (E e i) Hc cc u) :
    ∃ J : OwnEstimates W A L,
      (∀ e, (J.bounds e).sourcePrecision = min (floor / 2) 1 ∧
        (J.bounds e).joinPrecision = joinPrecision e ∧ (J.bounds e).fringePrecision = floor) ∧
      ListReplyWithinAt W A L cuts seed G Good width J := by
  obtain ⟨T, commonT, readyT⟩ := exists_common_threshold A H commonH
  let H' : RateThreshold m := ⟨Hc.comparisons ++ T.comparisons⟩
  have toC {P : FreePath F} {u : ℝ} (h : H'.Ready P u) : Hc.Ready P u := ((RateThreshold.ready_append Hc T).mp h).1
  have toE {P : FreePath F} {u : ℝ} (h : H'.Ready P u) (e : Fin v) : (H e).Ready P u := readyT ((RateThreshold.ready_append Hc T).mp h).2 e
  let c' : ℝ := max 1 (max cc (max c₁ (∑ e, c e)))
  have ce (e : Fin v) : c e ≤ c' := (Finset.single_le_sum (f := c) (fun e _ => c0 e) (Finset.mem_univ e)).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have cc' : cc ≤ c' := (le_max_left _ _).trans (le_max_right _ _)
  have c₁' : c₁ ≤ c' := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have c'0 : 0 < c' := zero_lt_one.trans_le (le_max_left _ _)
  have commonH' : CommonFar A H' := commonC.append commonT
  have cols : ∀ i a, (A.test i).geometry.commonStart < a →
      (∀ u ∈ Icc a (a + W.controls.safeIntervalLength), H'.Ready (A.test i).path u) →
        ∃ u ∈ Icc a (a + W.controls.safeIntervalLength), ∀ e, SafeColumn (E e i) H' c' u := fun i a after ready => by
    obtain ⟨u, hu, column⟩ := columns i a after fun u hu => toC (ready u hu)
    exact ⟨u, hu, fun e => SafeColumn.mono (column e) (fun u h => toC h) cc'⟩
  refine listReplyWithin_of_points_withPrecisions rooms order E lifts agree commonH' (p := floor) (fun e => ?_) joinPositive
    (fun e => (transitions e).mono (fun i u h => toE h e) c₁') rule live rules cols growth common
    (fun e i u after target inside => SafeColumn.mono (good e i u after target inside) (fun u h => toC h) cc')
  refine ((members e).monoWithPrecisions (fun i u h => toE h e) (c0 e) (ce e) (floorLe e) le_rfl).points
    commonH' c'0 floorPositive fun i a after ready => ?_
  obtain ⟨u, hu, column⟩ := cols i a after ready
  exact ⟨u, hu, column e⟩

/-- A finite collection of member estimates gives a joint reply on the
chosen short windows. -/
theorem listReplyWithin_of_members {C : PacketCore Tag F n b} {W : ListRequest m n k v b} {A : ControlledPacketTests F b W.controls ι}
    {L : Fin v → FrameAtom C} {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {G : Fin v → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    {width : ℝ} (rooms : A.InAngularRooms) (order : m + 3 ≤ W.controls.taylorOrder)
    (E : ∀ e i, PacketEvaluation (L e).core ((A.withItems (W.items e)).test i))
    (lifts : ∀ e i, (E e i).lift = (seed e i).lift)
    (agree : ∀ e i c word z, z ∈ (E e i).cutoffDomain c → z ∈ (seed e i).cutoffDomain c →
      ((E e i).cutoff c).jet word z = ((seed e i).cutoff c).jet word z)
    {H : Fin v → RateThreshold m} {c p : Fin v → ℝ} (commonH : ∀ e, CommonFar A (H e)) (c0 : ∀ e, 0 ≤ c e) (p0 : ∀ e, 0 < p e)
    (members : ∀ e, MemberBounds (E e) (H e) (c e) (p e))
    {c₁ : ℝ} (transitions : ∀ e, PointTransitions (A.withItems (W.items e)) (E e) (H e) c₁ (cuts e))
    {Hc : RateThreshold m} {cc : ℝ} (commonC : CommonFar A Hc)
    (columns : ∀ i a, (A.test i).geometry.commonStart < a →
      (∀ u ∈ Icc a (a + W.controls.safeIntervalLength), Hc.Ready (A.test i).path u) →
        ∃ u ∈ Icc a (a + W.controls.safeIntervalLength), ∀ e, SafeColumn (E e i) Hc cc u)
    (rule : ∀ e, (L e).core.Cutoff) (live : ∀ e i, Live (E e i) (rule e)) {M : ℝ}
    (rules : ∀ e i c z, z ∈ (E e i).cutoffDomain c → ∀ w ∈ (W.items e).derivatives, ‖((E e i).cutoff c).jet w z‖ ≤ M)
    (growth : ∀ e Q, Q.Refines (W.member e) → PacketLabelGrowth (A.withItems (W.items e)) (E e) Q (G e Q))
    {far : RateThreshold m} (common : CommonFar A far)
    (good : ∀ e i (u : ℝ), (A.test i).geometry.commonStart < u → ForwardTarget A far i u →
      GoodWindows (A.test i) W.controls.collarWindowConstant
        (Icc (u - width) (u + width))
        (packetRealSourcePath (A.test i)) (Good (seed e i).lift) u → SafeColumn (E e i) Hc cc u) :
    ListReplyWithin W A L cuts seed G Good width := by
  obtain ⟨floor, positive, lower⟩ := exists_positive_floor p p0
  obtain ⟨J, _, read⟩ := listReplyWithin_of_members_withPrecisions rooms order E lifts agree commonH c0
    positive lower p0 members transitions commonC columns rule live rules growth common good
  exact ⟨J, read⟩

/-- The member estimates give a list reply on the working request’s safe window. -/
theorem listReply_of_members {C : PacketCore Tag F n b} {W : ListRequest m n k v b} {A : ControlledPacketTests F b W.controls ι}
    {L : Fin v → FrameAtom C} {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {G : Fin v → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    (rooms : A.InAngularRooms) (order : m + 3 ≤ W.controls.taylorOrder)
    (E : ∀ e i, PacketEvaluation (L e).core ((A.withItems (W.items e)).test i))
    (lifts : ∀ e i, (E e i).lift = (seed e i).lift)
    (agree : ∀ e i c word z, z ∈ (E e i).cutoffDomain c → z ∈ (seed e i).cutoffDomain c →
      ((E e i).cutoff c).jet word z = ((seed e i).cutoff c).jet word z)
    {H : Fin v → RateThreshold m} {c p : Fin v → ℝ} (commonH : ∀ e, CommonFar A (H e)) (c0 : ∀ e, 0 ≤ c e) (p0 : ∀ e, 0 < p e)
    (members : ∀ e, MemberBounds (E e) (H e) (c e) (p e))
    {c₁ : ℝ} (transitions : ∀ e, PointTransitions (A.withItems (W.items e)) (E e) (H e) c₁ (cuts e))
    {Hc : RateThreshold m} {cc : ℝ} (commonC : CommonFar A Hc)
    (columns : ∀ i a, (A.test i).geometry.commonStart < a →
      (∀ u ∈ Icc a (a + W.controls.safeIntervalLength), Hc.Ready (A.test i).path u) →
        ∃ u ∈ Icc a (a + W.controls.safeIntervalLength), ∀ e, SafeColumn (E e i) Hc cc u)
    (rule : ∀ e, (L e).core.Cutoff) (live : ∀ e i, Live (E e i) (rule e)) {M : ℝ}
    (rules : ∀ e i c z, z ∈ (E e i).cutoffDomain c → ∀ w ∈ (W.items e).derivatives, ‖((E e i).cutoff c).jet w z‖ ≤ M)
    (growth : ∀ e Q, Q.Refines (W.member e) → PacketLabelGrowth (A.withItems (W.items e)) (E e) Q (G e Q))
    {far : RateThreshold m} (common : CommonFar A far)
    (good : ∀ e i (u : ℝ), (A.test i).geometry.commonStart < u → ForwardTarget A far i u →
      GoodWindows (A.test i) W.controls.collarWindowConstant
        (Icc (u - W.controls.safeIntervalLength) (u + W.controls.safeIntervalLength))
        (packetRealSourcePath (A.test i)) (Good (seed e i).lift) u → SafeColumn (E e i) Hc cc u) :
    ListReply W A L cuts seed G Good :=
  listReplyWithin_of_members (width := W.controls.safeIntervalLength) rooms order E lifts agree commonH c0 p0
    members transitions commonC columns rule live rules growth common good

end List

#print axioms exists_member_estimates
#print axioms exists_member_estimates_lists
#print axioms listReplyWithin_of_members_withPrecisions
#print axioms listReplyWithin_of_members
#print axioms listReply_of_members
#print axioms exists_solvedEvaluation_rules

end Hilbert16.CleanRoom.Series
