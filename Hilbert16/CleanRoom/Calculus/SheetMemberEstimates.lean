import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.CutoffLosses
import Hilbert16.CleanRoom.Calculus.FringeReads
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.MarkEvaluation
import Hilbert16.CleanRoom.Calculus.MemberEstimates
import Hilbert16.CleanRoom.Calculus.MemberPoints
import Hilbert16.CleanRoom.Calculus.MemberReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.NodePays
import Hilbert16.CleanRoom.Calculus.NodeServed
import Hilbert16.CleanRoom.Calculus.OldAnswerReads
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PointBounds
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.ServedBandReads
import Hilbert16.CleanRoom.Calculus.ServedTransitions
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetReplies
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.SolvedBandBounds
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedMemberBounds
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The estimates of a solved member from one sheet service

One sheet service of the graph over a family serves the trials of the old answer. What the old answer pays on these trials for the
member and for its backgrounds reads the sheets on the bands and serves them over the fringes, at the marks of the free paths. Where
the solved functions have the same germs at the lifts of an evaluation and at these marks, the evaluated solved member has its
estimates at points and its transitions.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–158,280–306,494–537,889–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)
open scoped Topology
open SheetService (memberAtlas memberClean)

section Thresholds

variable {m k : ℕ} {F : FlagSignature m k}

/-- A path far out at one level is ready for the threshold of this level. -/
theorem ready_of_far {P : FreePath F} {L u : ℝ} (h : Far P L u) : (farThreshold m L).Ready P u := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      exact h.log j
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      exact h.rate j
  · obtain ⟨i, _, he⟩ := List.mem_flatMap.mp he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have ij : i < j := by simpa using hj
    change L ≤ P.referenceLog i u + -1 * P.referenceLog j u
    linarith [h.gap i j ij]

/-- The threshold of a level is ready where the threshold of a higher level is. -/
theorem farThreshold_mono {P : FreePath F} {L L' u : ℝ} (h : (farThreshold m L').Ready P u) (le : L ≤ L') :
    (farThreshold m L).Ready P u :=
  ready_of_far ((farThreshold_ready h).mono le)

end Thresholds

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

section Payments

variable {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}
  {symbols : OwningDerivativeSymbols S.context} {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool}

/-- Steps read at a threshold are read at a stronger one. -/
theorem StepsRead.mono_threshold {ι' : Type} {T : ControlledPacketTests F (Fin.append b u) O ι'} {mark' next : ι' → Bool → Fin m → Tag}
    {sign : Bool} {j : Fin m} {Z : Finset (Source m q × FlagExponent m)} {β : ℝ} {d : ℕ} {H H' : RateThreshold m} {K : ℝ}
    {Box : Set (ComplexSpace ((n + q) + k))} (h : StepsRead symbols A₀ clean T mark' next sign j Z β d H K Box)
    (weaker : ∀ i x, H'.Ready (T.test i).path x → H.Ready (T.test i).path x) :
    StepsRead symbols A₀ clean T mark' next sign j Z β d H' K Box :=
  fun i x hx at' hν z clear high target inBox => h i x hx at' hν z clear high ⟨target.1, target.2.1, weaker i _ target.2.2⟩ inBox

/-- What the old answer pays for one atlas at a threshold it pays at a stronger one. -/
theorem AtlasPaid.mono {X : SheetService G V mark branch J ρ O A (N + 1)} {t : Finset (OldItem m q)} {d : ℕ} {H H' : RateThreshold m}
    {κ K p M K₀ p₀ : ℝ} {next : X.Index → Bool → Fin m → Tag} (h : AtlasPaid symbols A₀ clean X t d H κ K p M K₀ p₀ next)
    (common : CommonFar X.serving.actual H') (weaker : ∀ i x, H'.Ready (X.serving.actual.test i).path x → H.Ready (X.serving.actual.test i).path x) :
    AtlasPaid symbols A₀ clean X t d H' κ K p M K₀ p₀ next where
  le := h.le
  κ0 := h.κ0
  K0 := h.K0
  p0 := h.p0
  paid := fun a => (h.paid a).mono subset_rfl le_rfl weaker le_rfl h.K0.le le_rfl le_rfl
  common := common
  equations := h.equations
  flat := fun l => FlatPaid.mono (h.flat l) le_rfl weaker le_rfl h.K₀0 le_rfl le_rfl
  K₀0 := h.K₀0
  p₀0 := h.p₀0
  follows := h.follows

/-- The node of a band paid at a threshold is paid at a stronger one. -/
theorem BandPaid.mono {X : SheetService G V mark branch J ρ O A (N + 1)} {t : Finset (OldItem m q)} {d : ℕ} {H H' : RateThreshold m}
    {next : X.Index → Bool → Fin m → Tag} {nexts : Set (X.Index → Bool → Fin m → Tag)} {J' : ComplexSpace q ≃L[ℝ] ComplexSpace q}
    {sign : Bool} {j : Fin m} {D : Finset (Demand m n k q)} {gain c₀ δ α : ℝ}
    (h : BandPaid symbols A₀ clean X t d H next nexts J' sign j D gain c₀ δ α)
    (weaker : ∀ i x, H'.Ready (X.serving.actual.test i).path x → H.Ready (X.serving.actual.test i).path x) :
    BandPaid symbols A₀ clean X t d H' next nexts J' sign j D gain c₀ δ α := by
  obtain ⟨δ0, α0, Z₁, Y, Zs, β₁, K₁, K₂, K₃, owners, roots, listed, pays, steps⟩ := h
  exact ⟨δ0, α0, Z₁, Y, Zs, β₁, K₁, K₂, K₃, owners, roots.mono_threshold weaker, listed, pays,
    fun nx hx => ⟨fun z hz => ((steps nx hx).1 z hz).mono_threshold weaker, (steps nx hx).2.mono_threshold weaker⟩⟩

end Payments

/-- A flag evaluation on a test at other items is one on the test. -/
def flagOfItems {T' : Type} {K : PacketCore T' F n b} {Q : PacketRequest m n k b} {T : PacketTest F n b Q} {S' : PacketRequest m n k b}
    (E : PacketFlagEvaluation K (T.withItems S')) : PacketFlagEvaluation K T :=
  { E with }

section Core

variable (D : PullRoom G) {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool)
  (hC : clean = true → C.tree.array.IsPositive)
  (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
  (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y))
  (tag : G.Lift) (direction : Fin (n + k)) (lists : ItemDomainLists m n b)

local notation "solved" => listedCore (seriesCore G D path C clean hC inside marks) tag direction lists

/-- The logarithms of a solved member are the old ones pulled to the sheets. -/
theorem solved_logarithm (logs : C.logarithm = S.context.logarithm) (sign : Bool) (j l : Fin m) :
    (solved).logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l) := by
  rw [← logs]
  rfl

/-- The kept items and finite demands depend only on the symbolic
member, its logarithms and the gain. They are shared by both types of
sheet service. -/
def sheetMemberDemandPlan (logs : C.logarithm = S.context.logarithm) {gain c₀ : ℝ}
    (gain0 : 0 < gain) (c0 : 0 < c₀)
    (low : ∀ sign (j : Fin m), ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g) :=
  exists_member_estimates_lists D path C clean hC inside marks tag direction
    (fun sign j => congrFun (congrFun (congrFun logs sign) j) j) gain0 c0 low

/-- Reply estimates once the kept items have been fixed. -/
def SheetMemberEstimatesAt {gain c₀ : ℝ} (keptJ : Finset (OldItem m q)) (kept : TransitionRequest m → Finset (OldItem m q)) : Prop :=
  ∀ N : ℕ,
      ∃ (XJ : Finset (Demand m n k q)) (Xd : TransitionRequest m → Finset (Demand m n k q)),
        (∀ d ∈ XJ, d.Within keptJ) ∧ (∀ t, ∀ d ∈ Xd t, d.Within (kept t)) ∧
        ∀ (lists : ItemDomainLists m n b) {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
          {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
          {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {Ns : ℕ}
          (X : SheetService G V mark branch J ρ O A (Ns + 1)) (Wi : PacketRequest m n k b),
          GraphRules G → (∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j) → A.InAngularRooms → m + 6 ≤ c.taylorOrder →
          m + 6 ≤ O.taylorOrder → (∀ φ sign sign' (j : Fin m), j.val = 0 → mark φ sign j = mark φ sign' j) →
          (∀ w ∈ Wi.derivatives, w.length ≤ N) → ∀ {Y Y' : Finset (Bool × PacketLabel m)},
          TransitionLabels D path C clean hC inside marks tag direction lists (c.withItems Wi) Y Y' → LabelsOf (c.withItems Wi) Y Y' →
          ∀ {t : Finset (OldItem m q)} {d : ℕ} {Hp : RateThreshold m} {κ K p M K₀ p₀ : ℝ} {next : X.Index → Bool → Fin m → Tag},
          (∀ s, AtlasPaid (contextSymbols S) (memberAtlas C s) (memberClean clean s) X t d Hp κ K p M K₀ p₀ next) →
          OldItem.raw .main 0 ∈ t → ∀ {η η' : ℝ}, 0 < η → 0 ≤ η' → RegularBelow S J c₀ η → RegularBelow S (limitJacobian P) c₀ η' →
          ∀ {Zc : Set (ComplexSpace (n + q))}, Convex ℝ Zc → IsCompact Zc →
          (∀ s, LeavesOver (contextSymbols S) (memberAtlas C s) (memberClean clean s) (rawLabels t) Zc) →
          (∀ sign (w : ComplexSpace ((n + q) + k)), ordinaryPart (n + q) k w ∈ Zc →
            (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
            ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
              ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value (ordinaryPart (n + q) k y)) w).comp
                (unknownInclusion n k q))‖ ≤ 1 / 2) →
          (∀ a, ordinaryPart (n + q) k (X.trials.input a) ∈ Zc) → (∀ t ∈ closure c.ordinary.larger, t ∈ G.ordinary.complexDomain ∧ G.ordinary.complexInput t ∈ Zc) →
          (∀ sign (j : Fin m), j.val + 1 < m → ∀ s, ∃ δ α, 24 * (κ + 1) / δ ≤ c.minimumSideWeight ∧
            BandPaid (contextSymbols S) (memberAtlas C s) (memberClean clean s) X t d Hp next {next} J sign j XJ gain c₀ δ α) →
          (∀ tr ∈ Wi.transitions, (tr.band.val + 1 < m → ∀ s, ∃ δ α, 24 * (κ + 1) / δ ≤ c.minimumSideWeight ∧
              BandPaid (contextSymbols S) (memberAtlas C s) (memberClean clean s) X t d Hp next {next} J tr.sign tr.band (Xd tr) gain c₀ δ α) ∧
            (tr.band.val + 1 = m → ∀ s, ∃ δ α, BandPaid (contextSymbols S) (memberAtlas C s) (memberClean clean s) X t d Hp next
              (range fun T : G.Lift => fun _ _ _ => G.erase T) (limitJacobian P) tr.sign tr.band (Xd tr) gain c₀ δ α)) →
          (∀ y ∈ Y, coverItems (contextSymbols S) C.toPacketAtlas clean hC y.1 y.2 ⊆ t) →
          (∀ l, ∀ y ∈ Y', coverItems (contextSymbols S) (C.backgroundAtlas l) true (fun _ => C.background_positive l) y.1 y.2 ⊆ t) →
          LabelsGrow C.toPacketAtlas clean hC G c₀ Y t N Ns →
          (∀ l, LabelsGrow (C.backgroundAtlas l) true (fun _ => C.background_positive l) G c₀ Y' t N Ns) →
          (∀ l sign (j : Fin m) (D' : Set ℂ) (input : ℂ → ComplexSpace (n + k))
            (V : LiftedEvaluation (((listedCore (seriesCore G D path C clean hC inside marks) tag direction lists)).background sign j l) D' input) (z : ℂ), z ∈ D' → ∀ K mass : ℝ, 0 < K →
              SheetRead (contextSymbols S) (C.backgroundAtlas l) true {.raw .main 0} Ns c₀ K K mass sign j.castSucc V.lift (input z) →
                ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → ‖V.jet w z‖ ≤ Real.exp (bandConstant Ns K)) →
          ∀ {M' : ℝ}, (∀ E : ∀ i, PacketEvaluation (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) ((A.withItems Wi).test i), TerminalBounded E M') →
          ∀ (seed : ∀ i, PacketFlagEvaluation (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) ((A.withItems Wi).test i)) (last : ι → Bool → G.Lift) {Hg HT : RateThreshold m},
          CommonFar A Hg → (∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain → Hg.Ready (A.test i).path z.re →
            SameGerms (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) sign j ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z) ∧
              SameGerms (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) sign j (mark (A.test i).path.freeLog sign j) ((seed i).lift sign j) ((A.test i).input z)) →
          CommonFar A HT → (∀ i, TerminalCovered D path C clean hC inside marks tag direction lists ((A.withItems Wi).test i) (last i) Y Y' HT) →
          (∀ s i, RootRead (memberAtlas C s) (A.test i) (mark (A.test i).path.freeLog)) →
          ∀ (cuts : WorkingCuts (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) (c.withItems Wi)),
            (∀ t ht, cuts.truncation t ht = sourcePrefixTruncation ((listedCore (seriesCore G D path C clean hC inside marks) tag direction lists)).tree t.sign t.band t.prefixValues t.budget) →
            (∀ l sign j t ht matchAt, cuts.backgroundTruncation l sign j t ht matchAt =
              sourcePrefixTruncation (((listedCore (seriesCore G D path C clean hC inside marks) tag direction lists)).backgroundAtlas l).tree sign j 0 t.budget) →
            ∃ (H : RateThreshold m) (common : CommonFar (A.withItems Wi) H)
              (marked : ∀ i (z : ℂ), ((A.withItems Wi).test i).InWindow H z.re →
                MarkedAt (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) ((A.withItems Wi).test i) (seed i).lift (last i) z)
              (H' : RateThreshold m) (c' p' : ℝ), CommonFar (A.withItems Wi) H' ∧ 1 ≤ c' ∧ 0 < p' ∧
              MemberBounds (solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked) H' c' p' ∧
              ∀ c₁, 1 ≤ c₁ → PointTransitions (A.withItems Wi)
                (solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked) H' c₁ cuts

/-- The estimates of a solved member at points and its transitions, from one sheet service of the graph and what the old answer pays on
its trials for the member and its backgrounds, where the solved functions have the same germs at the lifts of the seeds and at the marks
of the free paths. The old items come first, then for every number of derivatives the demands at them.
The kept old items and the demands come before the item domains of the solved core.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–158,280–306,494–537,889–1105`. -/
theorem sheet_member_estimates_at_lists (logs : C.logarithm = S.context.logarithm)
    (backAtlas : ∀ l, C.backgroundAtlas l = S.context.backgroundAtlas l) {gain c₀ : ℝ} (gain0 : 0 < gain) (c0 : 0 < c₀)
    (low : ∀ sign (j : Fin m), ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g)  :
    let plan := sheetMemberDemandPlan D path C clean hC inside marks tag direction logs gain0 c0 low
    SheetMemberEstimatesAt D path C clean hC inside marks tag direction (gain := gain) (c₀ := c₀) plan.choose plan.choose_spec.choose := by
  classical
  intro plan
  intro N
  let fringe := plan.choose_spec.choose_spec.2.choose
  have fringePositive : 0 < fringe := plan.choose_spec.choose_spec.2.choose_spec.1
  obtain ⟨XJ, Xd, wJ, wX, est⟩ := plan.choose_spec.choose_spec.2.choose_spec.2 N
  refine ⟨XJ, Xd, wJ, wX, fun lists {V mark branch J ρ O c ι A Ns} X Wi rules erased rooms low₁ low' firstMarks words Y Y' tlabels labels
    t d Hp κ K p M K₀ p₀ next paid main0 η η' η0 η'0 regular regular' Zc convex compact over margin box room bandsJ bandsT cover cover'
    grow grow' flat M' termBound seed last Hg HT commonG germs commonT terminal roots cuts mainCuts backCuts => ?_⟩
  -- the payments at the threshold of the germs
  let Hq : RateThreshold m := ⟨Hg.comparisons ++ Hp.comparisons⟩
  have toP {Q : FreePath F} {x : ℝ} (h : Hq.Ready Q x) : Hp.Ready Q x := ((RateThreshold.ready_append Hg Hp).mp h).2
  have toG {Q : FreePath F} {x : ℝ} (h : Hq.Ready Q x) : Hg.Ready Q x := ((RateThreshold.ready_append Hg Hp).mp h).1
  have paid' (s : Option (Fin m)) : AtlasPaid (contextSymbols S) (memberAtlas C s) (memberClean clean s) X t d Hq κ K p M K₀ p₀ next :=
    (paid s).mono (commonG.append (paid s).common) fun i x h => toP h
  have order : m + 3 ≤ c.taylorOrder := by omega
  have logsK := solved_logarithm D path C clean hC inside marks tag direction lists logs
  let seeds : ∀ i, PacketFlagEvaluation (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) (A.test i) := fun i => flagOfItems (seed i)
  have germLog : ∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain → Hq.Ready (A.test i).path z.re →
      ∀ l, SameGermAt (((listedCore (seriesCore G D path C clean hC inside marks) tag direction lists)).logarithm sign j l) ((seeds i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z) :=
    fun i sign j z hz ready l => (germs i sign j z hz (toG ready)).1.logarithm l
  -- the bands
  have flatOf (l : Fin m) : FlatPaid X.serving.actual X.old (memberAtlas C (some l)) d Hq M K₀ p₀ := by
    show FlatPaid X.serving.actual X.old (C.backgroundAtlas l) d Hq M K₀ p₀
    rw [backAtlas]
    exact (paid' (some l)).flat l
  obtain ⟨Lm, bm⟩ := X.exists_bands_paid rules erased rooms order (paid' none) main0 η0 regular firstMarks
  choose Lb bb using fun l : Fin m => X.exists_bands_paid rules erased rooms order (paid' (some l)) main0 η0 regular firstMarks
  choose Lf bf using fun l : Fin m => X.exists_bounded_paid rules erased rooms order (paid' (some l)) (flatOf l) η0 regular firstMarks
  -- the joins and the transitions
  have hJ (x : Bool × Fin m) : ∃ L, x.2.val + 1 < m → X.BandServed C clean Hq gain c₀ XJ x.1 x.2 L := by
    by_cases h : x.2.val + 1 < m
    · obtain ⟨L, hL⟩ := X.exists_band_served rules erased rooms low₁ low' C clean paid' η0 η'0 regular regular' convex compact over margin
        box room x.1 x.2 (fun h' s => (bandsJ x.1 x.2 h' s).imp fun δ hδ => hδ.imp fun α hα => ⟨hα.1, hα.2.mono fun i y r => toP r⟩)
        (fun h' => absurd h' (by omega))
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose LJ servedJ using hJ
  have hT (tr : TransitionRequest m) : ∃ L, tr ∈ Wi.transitions → X.BandServed C clean Hq gain c₀ (Xd tr) tr.sign tr.band L := by
    by_cases h : tr ∈ Wi.transitions
    · obtain ⟨L, hL⟩ := X.exists_band_served rules erased rooms low₁ low' C clean paid' η0 η'0 regular regular' convex compact over margin
        box room tr.sign tr.band
        (fun h' s => ((bandsT tr h).1 h' s).imp fun δ hδ => hδ.imp fun α hα => ⟨hα.1, hα.2.mono fun i y r => toP r⟩)
        (fun h' s => ((bandsT tr h).2 h' s).imp fun δ hδ => hδ.imp fun α hα => hα.mono fun i y r => toP r)
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose LT servedT using hT
  -- one level for all reads
  let L : ℝ := |Lm| + ∑ l, (|Lb l| + |Lf l|) + ∑ x, |LJ x| + ∑ tr ∈ Wi.transitions.toFinset, |LT tr|
  have s₁ : 0 ≤ ∑ l, (|Lb l| + |Lf l|) := Finset.sum_nonneg fun l _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have s₂ : 0 ≤ ∑ x, |LJ x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have s₃ : 0 ≤ ∑ tr ∈ Wi.transitions.toFinset, |LT tr| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have leM : Lm ≤ L := by linarith [le_abs_self Lm]
  have leB (l : Fin m) : Lb l ≤ L := by
    have := Finset.single_le_sum (f := fun l => |Lb l| + |Lf l|) (fun l _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ l)
    linarith [le_abs_self (Lb l), abs_nonneg (Lf l), abs_nonneg Lm]
  have leF (l : Fin m) : Lf l ≤ L := by
    have := Finset.single_le_sum (f := fun l => |Lb l| + |Lf l|) (fun l _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ l)
    linarith [le_abs_self (Lf l), abs_nonneg (Lb l), abs_nonneg Lm]
  have leJ (x : Bool × Fin m) : LJ x ≤ L := by
    have := Finset.single_le_sum (f := fun x => |LJ x|) (fun x _ => abs_nonneg _) (Finset.mem_univ x)
    linarith [le_abs_self (LJ x), abs_nonneg Lm]
  have leT (tr : TransitionRequest m) (h : tr ∈ Wi.transitions) : LT tr ≤ L := by
    have := Finset.single_le_sum (f := fun tr => |LT tr|) (fun x _ => abs_nonneg _) (List.mem_toFinset.mpr h)
    linarith [le_abs_self (LT tr), abs_nonneg Lm]
  let H : RateThreshold m := ⟨HT.comparisons ++ (X.far.comparisons ++ (Hq.comparisons ++ (farThreshold m L).comparisons))⟩
  have sub {Q : FreePath F} {x L' : ℝ} (le : L' ≤ L) (h : H.Ready Q x) :
      (⟨X.far.comparisons ++ (Hq.comparisons ++ (farThreshold m L').comparisons)⟩ : RateThreshold m).Ready Q x := by
    obtain ⟨_, rest⟩ := (RateThreshold.ready_append HT _).mp h
    obtain ⟨hX, rest⟩ := (RateThreshold.ready_append X.far _).mp rest
    obtain ⟨hq, hL⟩ := (RateThreshold.ready_append Hq _).mp rest
    exact (RateThreshold.ready_append X.far _).mpr ⟨hX, (RateThreshold.ready_append Hq _).mpr ⟨hq, farThreshold_mono hL le⟩⟩
  have toT {Q : FreePath F} {x : ℝ} (h : H.Ready Q x) : HT.Ready Q x := ((RateThreshold.ready_append HT _).mp h).1
  have toQ {Q : FreePath F} {x : ℝ} (h : H.Ready Q x) : Hq.Ready Q x :=
    ((RateThreshold.ready_append Hq _).mp ((RateThreshold.ready_append X.far _).mp ((RateThreshold.ready_append HT _).mp h).2).2).1
  have common : CommonFar (A.withItems Wi) H :=
    commonT.append (X.common.append ((commonG.append (paid none).common).append (farThreshold_common A L)))
  -- the constants
  let K' : ℝ := max (max 1 X.size) (max κ (max K (max M K₀)))
  let p' : ℝ := min p p₀
  have one : (1 : ℝ) ≤ K' := (le_max_left _ _).trans (le_max_left _ _)
  have K'0 : 0 < K' := zero_lt_one.trans_le one
  have hX : max 1 X.size ≤ K' := le_max_left _ _
  have hκ : κ ≤ K' := (le_max_left _ _).trans (le_max_right _ _)
  have hK : K ≤ K' := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hM : M ≤ K' := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hK₀ : K₀ ≤ K' := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have p'0 : 0 < p' := lt_min (paid none).p0 (paid none).p₀0
  have hp : p' ≤ p := min_le_left _ _
  have hp₀ : p' ≤ p₀ := min_le_right _ _
  have below {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).belowSide) :
      z ∈ ((A.test i).geometry.room sign j).domain := BandRoom.belowSide_subset_domain _ hz
  have toX {Q : FreePath F} {x : ℝ} (h : H.Ready Q x) : X.far.Ready Q x :=
    ((RateThreshold.ready_append X.far _).mp ((RateThreshold.ready_append HT _).mp h).2).1
  -- the reads at the marks of the paths
  have main : BandsRead C.toPacketAtlas clean A (fun i => mark (A.test i).path.freeLog) t Ns H c₀ K' (bandSize A K')
      (bandMass A K' p') :=
    BandsRead.mono (bm (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) seeds logsK (fun i sign j z hz _ r _ => germLog i sign j z hz r) (roots none)) subset_rfl le_rfl
      (fun i x h => sub leM h) hX (fun i sign j z hz => bandSize_mono A hκ (below hz))
      (fun i sign j z hz => bandMass_mono A hK K'0.le hp (below hz))
  have back (l : Fin m) : BandsRead (C.backgroundAtlas l) true A (fun i => mark (A.test i).path.freeLog) t Ns H c₀ K'
      (bandSize A K') (bandMass A K' p') :=
    BandsRead.mono (bb l (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) seeds logsK (fun i sign j z hz _ r _ => germLog i sign j z hz r) (roots (some l))) subset_rfl le_rfl
      (fun i x h => sub (leB l) h) hX (fun i sign j z hz => bandSize_mono A hκ (below hz))
      (fun i sign j z hz => bandMass_mono A hK K'0.le hp (below hz))
  have bounded (l : Fin m) : BandsRead (C.backgroundAtlas l) true A (fun i => mark (A.test i).path.freeLog) {.raw .main 0} Ns H c₀ K'
      (fun _ _ _ _ => K') (bandMass A K' p') :=
    BandsRead.mono (bf l (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) seeds logsK (fun i sign j z hz _ r _ => germLog i sign j z hz r) (roots (some l))) subset_rfl le_rfl
      (fun i x h => sub (leF l) h) hX (fun _ _ _ _ _ => hM) (fun i sign j z hz => bandMass_mono A hK₀ K'0.le hp₀ (below hz))
  have terminal' (i : ι) : TerminalCovered D path C clean hC inside marks tag direction lists ((A.withItems Wi).test i) (last i) Y Y' H :=
    ⟨fun sign ν hy sign' j' z hz ready => (terminal i).main sign ν hy sign' j' z hz (toT ready),
      fun l sign ν hy needed sign' j' z hz ready => (terminal i).background l sign ν hy needed sign' j' z hz (toT ready)⟩
  have germs' : ∀ i sign (j : Fin m) z, z ∈ (((A.withItems Wi).test i).geometry.room sign j).belowSide →
      H.Ready ((A.withItems Wi).test i).path z.re →
      SameGerms (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) sign j ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j) (((A.withItems Wi).test i).input z) ∧
        SameGerms (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) sign j (mark (A.test i).path.freeLog sign j) ((seed i).lift sign j) (((A.withItems Wi).test i).input z) :=
    fun i sign j z hz ready => germs i sign j z hz.1 (toG (toQ ready))
  have joins : ∀ sign (j : Fin m), j.val + 1 < m → ∀ i z, z ∈ (((A.withItems Wi).test i).geometry.room sign j).fringe →
      H.Ready ((A.withItems Wi).test i).path z.re → ∀ l, ServedPoint (contextSymbols S) (C.backgroundAtlas l) true gain c₀ XJ sign j
        (mark (A.test i).path.freeLog sign j) (nextMark (mark (A.test i).path.freeLog) (last i) sign j) (((A.withItems Wi).test i).input z) :=
    fun sign j h i z hz ready l => (servedJ (sign, j) h seeds logsK last i z hz (sub (leJ _) ready)
      fun l' => germLog i sign j z hz.1 (toQ ready) l').2 l
  have nodes : ∀ tr ∈ (c.withItems Wi).transitions, FringeServed C clean (A.withItems Wi) (fun i => mark (A.test i).path.freeLog) last H
      gain c₀ (Xd tr) tr.sign tr.band :=
    fun tr htr i z hz ready => servedT tr htr seeds logsK last i z hz (sub (leT tr htr) ready)
      fun l' => germLog i tr.sign tr.band z hz.1 (toQ ready) l'
  obtain ⟨marked, H', c', joinPrecision, -, commonH', one', joinPositive, member, trans⟩ := est lists (c.withItems Wi) words ι (A.withItems Wi) rooms order tlabels
    labels K'0 p'0 cover cover' grow grow' flat termBound seed last common (fun i => mark (A.test i).path.freeLog) germs' main back bounded
    terminal' joins nodes cuts mainCuts backCuts
  let p'' := min (min (p' / 2) fringe) joinPrecision
  have p''0 : 0 < p'' := lt_min (lt_min (half_pos p'0) fringePositive) joinPositive
  have commonMember : MemberBounds _ H' c' p'' :=
    member.monoWithPrecisions (fun _ _ h => h) (zero_le_one.trans one') le_rfl
      (min_le_left _ _) (min_le_right _ _)
  exact ⟨H, common, marked, H', c', p'', commonH', one', p''0, commonMember, trans⟩

theorem exists_sheet_member_estimates_lists (logs : C.logarithm = S.context.logarithm)
    (backAtlas : ∀ l, C.backgroundAtlas l = S.context.backgroundAtlas l) {gain c₀ : ℝ} (gain0 : 0 < gain) (c0 : 0 < c₀)
    (low : ∀ sign (j : Fin m), ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g)  :
    ∃ (keptJ : Finset (OldItem m q)) (kept : TransitionRequest m → Finset (OldItem m q)), (∀ t, kept t = kept { t with budget := (⌈t.budget⌉₊ : ℝ) }) ∧
      SheetMemberEstimatesAt D path C clean hC inside marks tag direction (gain := gain) (c₀ := c₀) keptJ kept := by
  let plan := sheetMemberDemandPlan D path C clean hC inside marks tag direction logs gain0 c0 low
  exact ⟨_, _, plan.choose_spec.choose_spec.1.2,
    sheet_member_estimates_at_lists D path C clean hC inside marks tag direction logs backAtlas gain0 c0 low⟩

/-- The estimates of a solved member at points and its transitions, from one sheet service of the graph and what the old answer pays on
its trials for the member and its backgrounds, where the solved functions have the same germs at the lifts of the seeds and at the marks
of the free paths. The old items come first, then for every number of derivatives the demands at them.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–158,280–306,494–537,889–1105`. -/
theorem exists_sheet_member_estimates (logs : C.logarithm = S.context.logarithm)
    (backAtlas : ∀ l, C.backgroundAtlas l = S.context.backgroundAtlas l) {gain c₀ : ℝ} (gain0 : 0 < gain) (c0 : 0 < c₀)
    (low : ∀ sign (j : Fin m), ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g) :
    ∃ (keptJ : Finset (OldItem m q)) (kept : TransitionRequest m → Finset (OldItem m q)), ∀ N : ℕ,
      ∃ (XJ : Finset (Demand m n k q)) (Xd : TransitionRequest m → Finset (Demand m n k q)),
        (∀ d ∈ XJ, d.Within keptJ) ∧ (∀ t, ∀ d ∈ Xd t, d.Within (kept t)) ∧
        ∀ {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
          {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
          {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {Ns : ℕ}
          (X : SheetService G V mark branch J ρ O A (Ns + 1)) (Wi : PacketRequest m n k b),
          GraphRules G → (∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j) → A.InAngularRooms → m + 6 ≤ c.taylorOrder →
          m + 6 ≤ O.taylorOrder → (∀ φ sign sign' (j : Fin m), j.val = 0 → mark φ sign j = mark φ sign' j) →
          (∀ w ∈ Wi.derivatives, w.length ≤ N) → ∀ {Y Y' : Finset (Bool × PacketLabel m)},
          TransitionLabels D path C clean hC inside marks tag direction lists (c.withItems Wi) Y Y' → LabelsOf (c.withItems Wi) Y Y' →
          ∀ {t : Finset (OldItem m q)} {d : ℕ} {Hp : RateThreshold m} {κ K p M K₀ p₀ : ℝ} {next : X.Index → Bool → Fin m → Tag},
          (∀ s, AtlasPaid (contextSymbols S) (memberAtlas C s) (memberClean clean s) X t d Hp κ K p M K₀ p₀ next) →
          OldItem.raw .main 0 ∈ t → ∀ {η η' : ℝ}, 0 < η → 0 ≤ η' → RegularBelow S J c₀ η → RegularBelow S (limitJacobian P) c₀ η' →
          ∀ {Zc : Set (ComplexSpace (n + q))}, Convex ℝ Zc → IsCompact Zc →
          (∀ s, LeavesOver (contextSymbols S) (memberAtlas C s) (memberClean clean s) (rawLabels t) Zc) →
          (∀ sign (w : ComplexSpace ((n + q) + k)), ordinaryPart (n + q) k w ∈ Zc →
            (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
            ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
              ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value (ordinaryPart (n + q) k y)) w).comp
                (unknownInclusion n k q))‖ ≤ 1 / 2) →
          (∀ a, ordinaryPart (n + q) k (X.trials.input a) ∈ Zc) → (∀ t ∈ closure c.ordinary.larger, t ∈ G.ordinary.complexDomain ∧ G.ordinary.complexInput t ∈ Zc) →
          (∀ sign (j : Fin m), j.val + 1 < m → ∀ s, ∃ δ α, 24 * (κ + 1) / δ ≤ c.minimumSideWeight ∧
            BandPaid (contextSymbols S) (memberAtlas C s) (memberClean clean s) X t d Hp next {next} J sign j XJ gain c₀ δ α) →
          (∀ tr ∈ Wi.transitions, (tr.band.val + 1 < m → ∀ s, ∃ δ α, 24 * (κ + 1) / δ ≤ c.minimumSideWeight ∧
              BandPaid (contextSymbols S) (memberAtlas C s) (memberClean clean s) X t d Hp next {next} J tr.sign tr.band (Xd tr) gain c₀ δ α) ∧
            (tr.band.val + 1 = m → ∀ s, ∃ δ α, BandPaid (contextSymbols S) (memberAtlas C s) (memberClean clean s) X t d Hp next
              (range fun T : G.Lift => fun _ _ _ => G.erase T) (limitJacobian P) tr.sign tr.band (Xd tr) gain c₀ δ α)) →
          (∀ y ∈ Y, coverItems (contextSymbols S) C.toPacketAtlas clean hC y.1 y.2 ⊆ t) →
          (∀ l, ∀ y ∈ Y', coverItems (contextSymbols S) (C.backgroundAtlas l) true (fun _ => C.background_positive l) y.1 y.2 ⊆ t) →
          LabelsGrow C.toPacketAtlas clean hC G c₀ Y t N Ns →
          (∀ l, LabelsGrow (C.backgroundAtlas l) true (fun _ => C.background_positive l) G c₀ Y' t N Ns) →
          (∀ l sign (j : Fin m) (D' : Set ℂ) (input : ℂ → ComplexSpace (n + k))
            (V : LiftedEvaluation ((solved).background sign j l) D' input) (z : ℂ), z ∈ D' → ∀ K mass : ℝ, 0 < K →
              SheetRead (contextSymbols S) (C.backgroundAtlas l) true {.raw .main 0} Ns c₀ K K mass sign j.castSucc V.lift (input z) →
                ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → ‖V.jet w z‖ ≤ Real.exp (bandConstant Ns K)) →
          ∀ {M' : ℝ}, (∀ E : ∀ i, PacketEvaluation solved ((A.withItems Wi).test i), TerminalBounded E M') →
          ∀ (seed : ∀ i, PacketFlagEvaluation solved ((A.withItems Wi).test i)) (last : ι → Bool → G.Lift) {Hg HT : RateThreshold m},
          CommonFar A Hg → (∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain → Hg.Ready (A.test i).path z.re →
            SameGerms solved sign j ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z) ∧
              SameGerms solved sign j (mark (A.test i).path.freeLog sign j) ((seed i).lift sign j) ((A.test i).input z)) →
          CommonFar A HT → (∀ i, TerminalCovered D path C clean hC inside marks tag direction lists ((A.withItems Wi).test i) (last i) Y Y' HT) →
          (∀ s i, RootRead (memberAtlas C s) (A.test i) (mark (A.test i).path.freeLog)) →
          ∀ (cuts : WorkingCuts solved (c.withItems Wi)),
            (∀ t ht, cuts.truncation t ht = sourcePrefixTruncation (solved).tree t.sign t.band t.prefixValues t.budget) →
            (∀ l sign j t ht matchAt, cuts.backgroundTruncation l sign j t ht matchAt =
              sourcePrefixTruncation ((solved).backgroundAtlas l).tree sign j 0 t.budget) →
            ∃ (H : RateThreshold m) (common : CommonFar (A.withItems Wi) H)
              (marked : ∀ i (z : ℂ), ((A.withItems Wi).test i).InWindow H z.re →
                MarkedAt solved ((A.withItems Wi).test i) (seed i).lift (last i) z)
              (H' : RateThreshold m) (c' p' : ℝ), CommonFar (A.withItems Wi) H' ∧ 1 ≤ c' ∧ 0 < p' ∧
              MemberBounds (solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked) H' c' p' ∧
              ∀ c₁, 1 ≤ c₁ → PointTransitions (A.withItems Wi)
                (solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked) H' c₁ cuts := by
  obtain ⟨keptJ, kept, -, stage⟩ := exists_sheet_member_estimates_lists D path C clean hC inside marks tag direction logs backAtlas gain0 c0 low
  exact ⟨keptJ, kept, fun N => by obtain ⟨XJ, Xd, wJ, wX, h⟩ := stage N; exact ⟨XJ, Xd, wJ, wX, h lists⟩⟩

end Core

#print axioms ready_of_far
#print axioms AtlasPaid.mono
#print axioms BandPaid.mono
#print axioms exists_sheet_member_estimates
#print axioms exists_sheet_member_estimates_lists

end Hilbert16.CleanRoom.Series
