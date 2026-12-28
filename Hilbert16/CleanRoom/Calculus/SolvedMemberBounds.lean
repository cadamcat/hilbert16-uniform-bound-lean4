import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.CutoffLosses
import Hilbert16.CleanRoom.Calculus.GermTransfer
import Hilbert16.CleanRoom.Calculus.MarkEvaluation
import Hilbert16.CleanRoom.Calculus.MemberPoints
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PointBounds
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.ServedTransitions
import Hilbert16.CleanRoom.Calculus.SolvedBandBounds
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedCores
import Hilbert16.CleanRoom.Calculus.SolvedJoins
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalJets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.RequestRooms.AngularRooms
/-! # The estimates of a solved member from read sheets and served nodes

The sheets of the graph are read on the bands, and two adjacent sheets serve the requested transitions and the small transition
of every background on the owning fringes. Then the evaluated solved member has its estimates at points, and its transitions with
the canonical truncations of its trees.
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

/-- The determination of the band after a band, or the terminal one. -/
def nextMark (mark : Bool → Fin m → G.Lift) (last : Bool → G.Lift) (sign : Bool) (j : Fin m) : G.Lift :=
  if h : j.val + 1 < m then mark sign ⟨j.val + 1, h⟩ else last sign

/-- Same germs at the bands of two determinations give the germs of two adjacent bands at the next determinations. -/
theorem germsServed_of_marks {K : PacketCore G.Lift F n b} {mark mark' : Bool → Fin m → G.Lift} {last : Bool → G.Lift} {sign : Bool}
    {j : Fin m} {y : ComplexSpace (n + k)} (here : SameGerms K sign j (mark sign j) (mark' sign j) y)
    (next : ∀ h : j.val + 1 < m, SameGerms K sign ⟨j.val + 1, h⟩ (mark sign ⟨j.val + 1, h⟩) (mark' sign ⟨j.val + 1, h⟩) y) :
    GermsServed K sign j (mark sign j) (nextMark mark last sign j) (mark' sign j) (nextMark mark' last sign j) y := by
  refine ⟨here, fun h => ?_, fun h => ?_⟩
  · simp only [nextMark, dif_pos h]
    exact next h
  · have not : ¬ j.val + 1 < m := by omega
    simp only [nextMark, dif_neg not]

section Core

variable (D : PullRoom G) {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool)
  (hC : clean = true → C.tree.array.IsPositive)
  (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
  (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y))
  (tag : G.Lift) (direction : Fin (n + k)) (lists : ItemDomainLists m n b)

local notation "solved" => listedCore (seriesCore G D path C clean hC inside marks) tag direction lists

/-- Labels which contain the parents and the children of the canonical truncations of all transitions.
Source: `03-separation.tex:91–98,132–147`; `04-calculus.tex:46–57,141–158,280–304`. -/
structure TransitionLabels (W : PacketRequest m n k b) (Y Y' : Finset (Bool × PacketLabel m)) : Prop where
  parent : ∀ t ∈ W.transitions, (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)) ∈ Y
  child : ∀ t ∈ W.transitions, ∀ a ∈ (sourcePrefixTruncation (solved).tree t.sign t.band t.prefixValues t.budget).terms,
    (t.sign, PacketLabel.child t.band t.prefixValues a) ∈ Y
  back_parent : ∀ t ∈ W.transitions, (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)) ∈ Y'
  back_child : ∀ t ∈ W.transitions, ∀ l,
    ∀ a ∈ (sourcePrefixTruncation ((solved).backgroundAtlas l).tree t.sign t.band t.prefixValues t.budget).terms,
      (t.sign, PacketLabel.child t.band t.prefixValues a) ∈ Y'
  zero_child : ∀ t ∈ W.transitions, ∀ l,
    ∀ a ∈ (sourcePrefixTruncation ((solved).backgroundAtlas l).tree t.sign t.band 0 t.budget).terms,
      (t.sign, PacketLabel.child t.band 0 a) ∈ Y'

variable {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}

/-- Over the fringe of a band two adjacent sheets of the graph meet the demands for a scalar and for all backgrounds.
Source: `04-calculus.tex:46–77,95–109,943–1004`. -/
def FringeServed (A : ControlledPacketTests F b W ι) (mark : ι → Bool → Fin m → G.Lift) (last : ι → Bool → G.Lift) (H : RateThreshold m)
    (gain c : ℝ) (X : Finset (Demand m n k q)) (sign : Bool) (j : Fin m) : Prop :=
  ∀ i z, z ∈ ((A.test i).geometry.room sign j).fringe → H.Ready (A.test i).path z.re →
    ServedPoint (contextSymbols S) C.toPacketAtlas clean gain c X sign j (mark i sign j) (nextMark (mark i) (last i) sign j) ((A.test i).input z) ∧
    ∀ l, ServedPoint (contextSymbols S) (C.backgroundAtlas l) true gain c X sign j (mark i sign j) (nextMark (mark i) (last i) sign j)
      ((A.test i).input z)

/-- A raw function of an evaluated solved member is evaluated where it is defined at the determination of its label. -/
theorem solvedEvaluation_domain (seed : ∀ i, PacketFlagEvaluation solved (A.test i)) (last : ι → Bool → G.Lift) {H : RateThreshold m}
    (common : CommonFar A H) (marked : ∀ i (z : ℂ), (A.test i).InWindow H z.re → MarkedAt solved (A.test i) (seed i).lift (last i) z)
    {i : ι} {z : ℂ} {sign' : Bool} {j' : Fin m} (room : z ∈ ((A.test i).geometry.room sign' j').belowSide) {sign : Bool} {α : PacketLabel m} :
    (Nonempty (RepresentativeAt ((solved).raw sign α) (labelMark (seed i).lift (last i) sign α) ((A.test i).input z)) →
      z ∈ (solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked i).domain sign α) ∧
    ∀ l, Nonempty (RepresentativeAt (((solved).backgroundAtlas l).raw sign α) (labelMark (seed i).lift (last i) sign α) ((A.test i).input z)) →
      z ∈ (solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked i).backgroundRawDomain l sign α :=
  ⟨fun h => ⟨room_mem (BandRoom.belowSide_subset_domain _ room), mem_tagDomain h⟩,
    fun _ h => ⟨room_mem (BandRoom.belowSide_subset_domain _ room), mem_tagDomain h⟩⟩

/-- The band and fringe estimates give the pointwise precision. Only the
collar estimate converts the fringe scale to the cost of the chosen join.
Source: `03-separation.tex:91–205`; `04-calculus.tex:90–158,417–429`. -/
theorem BandEstimates.memberWithPrecisions {E : ∀ i, PacketEvaluation solved (A.test i)} {H : RateThreshold m} {c p β M : ℝ}
    (bands : BandEstimates D path C clean hC inside marks tag direction lists E H c p) (rooms : A.InAngularRooms) (p0 : 0 < p) (c0 : 0 < c)
    (β0 : 0 < β) (words : List (ComplexDerivativeSlot (n + k)) → Prop) (nil : words []) (all : ∀ w ∈ W.derivatives, words w)
    (joins : ∀ i l sign (j : Fin m) (h : j.val + 1 < m) z, z ∈ ((A.test i).geometry.room sign j).fringe → H.Ready (A.test i).path z.re →
      ∀ w, words w → ‖((E i).background sign j l).jet w z - ((E i).background sign ⟨j.val + 1, h⟩ l).jet w z‖ ≤
        Real.exp (-β * (((A.test i).geometry.determination sign j).scale j z).re))
    (terminal : TerminalBounded E M) :
    ∃ L c' joinPrecision, c ≤ c' ∧ 1 ≤ c' ∧ 0 < joinPrecision ∧
      MemberBounds E ⟨H.comparisons ++ (farThreshold m L).comparisons⟩ c' (min p β) joinPrecision := by
  obtain ⟨L, κ, κ0, collar⟩ := exists_collar_cost A rooms
  let c' := max c (max 1 M)
  have one : 1 ≤ c' := (le_max_left _ _).trans (le_max_right _ _)
  let p' := min p β
  let H' : RateThreshold m := ⟨H.comparisons ++ (farThreshold m L).comparisons⟩
  have split {i : ι} {x : ℝ} (h : H'.Ready (A.test i).path x) : H.Ready (A.test i).path x ∧ Far (A.test i).path L x :=
    ⟨((RateThreshold.ready_append H (farThreshold m L)).mp h).1, farThreshold_ready ((RateThreshold.ready_append H (farThreshold m L)).mp h).2⟩
  have move {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (A.test i).admittedRegion H' sign j .band) :
      z ∈ (A.test i).admittedRegion H sign j .band := ⟨hz.1, hz.2.1, (split hz.2.2).1⟩
  have hc : c ≤ c' := le_max_left _ _
  have size {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
      Real.exp (c * ownSize (A.test i) sign j z) ≤ Real.exp (c' * ownSize (A.test i) sign j z) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc
      (((A.test i).geometry.scale_re_positive le_rfl hz).le.trans (scale_le_ownSize _ _ _ _)))
  have mass {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
      c * defectSize ((A.test i).geometry.determination sign j) j p z ≤ c' * defectSize ((A.test i).geometry.determination sign j) j p' z :=
    mul_le_mul hc (defectSize_anti hz (min_le_left _ _)) (defectSize_nonneg _ _ _ _) (c0.le.trans hc)
  refine ⟨L, c', β * κ, hc, one, mul_pos β0 κ0, ⟨fun i z hz => bands.coverage i z ⟨hz.1, (split hz.2).1⟩,
    fun i sign j α z hz demand => (bands.raw i sign j α z (move hz) demand).mono (size hz.1.1) (mass hz.1.1),
    fun i sign j α l z hz demand => (bands.label i sign j α l z (move hz) demand).mono (size hz.1.1) (mass hz.1.1),
    fun i sign j l z hz => (bands.background i sign j l z (move hz)).mono hc (mass hz.1.1),
    fun i sign j l z hz ready w hw => (bands.backgrounds i sign j l z hz (split ready).1 w hw).trans hc,
    fun i sign j h l z hz ready w hw => ?_, fun i sign j h l z hz ready => ?_,
    fun i sign α top asked sign' j' z room here w hw => (terminal i sign α top asked sign' j' z room here w hw).trans
      ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  · have small := joins i l sign j h z (collar_subset_fringe _ _ _ hz) (split ready).1 w (hw.elim (fun e => e ▸ nil) (all w))
    refine small.trans ((Real.exp_le_exp.mpr ?_).trans (le_mul_of_one_le_left (Real.exp_pos _).le one))
    have low := collar i sign j z hz (split ready).2
    simpa only [neg_mul, mul_assoc] using neg_le_neg (mul_le_mul_of_nonneg_left low β0.le)
  · have small := joins i l sign j h z hz (split ready).1 [] nil
    refine small.trans ((Real.exp_le_exp.mpr ?_).trans (le_mul_of_one_le_left (Real.exp_pos _).le one))
    have positive := ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
    have hp : p' ≤ β := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hp positive]

/-- The solved member bounds at a common precision for bands and collars. -/
theorem BandEstimates.member {E : ∀ i, PacketEvaluation solved (A.test i)} {H : RateThreshold m} {c p β M : ℝ}
    (bands : BandEstimates D path C clean hC inside marks tag direction lists E H c p) (rooms : A.InAngularRooms) (p0 : 0 < p) (c0 : 0 < c)
    (β0 : 0 < β) (words : List (ComplexDerivativeSlot (n + k)) → Prop) (nil : words []) (all : ∀ w ∈ W.derivatives, words w)
    (joins : ∀ i l sign (j : Fin m) (h : j.val + 1 < m) z, z ∈ ((A.test i).geometry.room sign j).fringe → H.Ready (A.test i).path z.re →
      ∀ w, words w → ‖((E i).background sign j l).jet w z - ((E i).background sign ⟨j.val + 1, h⟩ l).jet w z‖ ≤
        Real.exp (-β * (((A.test i).geometry.determination sign j).scale j z).re))
    (terminal : TerminalBounded E M) :
    ∃ L c' p', c ≤ c' ∧ 1 ≤ c' ∧ 0 < p' ∧ MemberBounds E ⟨H.comparisons ++ (farThreshold m L).comparisons⟩ c' p' := by
  obtain ⟨L, c', joinPrecision, grows, one, joinPositive, bounds⟩ :=
    BandEstimates.memberWithPrecisions D path C clean hC inside marks tag direction lists
      bands rooms p0 c0 β0 words nil all joins terminal
  refine ⟨L, c', min (min p β) joinPrecision, grows, one, lt_min (lt_min p0 β0) joinPositive, ?_⟩
  exact bounds.monoWithPrecisions (fun _ _ h => h) (zero_le_one.trans one) le_rfl (min_le_left _ _) (min_le_right _ _)

/-- The transitions of an evaluated solved member with the canonical truncations. The old items of a transition are fixed with it.
The kept old items and the demands come before the item domains of the solved core.
Source: `03-separation.tex:91–147,1107–1115`; `04-calculus.tex:46–158,280–306,494–537,1005–1105`. -/
theorem exists_member_transitions_lists (logs : ∀ sign j, C.logarithm sign j j = S.context.logarithm sign j j) {gain c : ℝ} (gain0 : 0 < gain)
    (c0 : 0 < c) (low : ∀ sign (j : Fin m), ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g) :
    ∃ kept : TransitionRequest m → Finset (OldItem m q),
      (MemberTransitionPrefixes kept ∧ ∀ t, kept t = kept { t with budget := (⌈t.budget⌉₊ : ℝ) }) ∧ ∀ N : ℕ, ∃ X : TransitionRequest m → Finset (Demand m n k q),
      (∀ t, ∀ d ∈ X t, d.Within (kept t)) ∧
      ∀ (lists : ItemDomainLists m n b) (W : PacketRequest m n k b), (∀ w ∈ W.derivatives, w.length ≤ N) → ∀ (ι : Type) (A : ControlledPacketTests F b W ι)
        {Y Y' : Finset (Bool × PacketLabel m)}, TransitionLabels D path C clean hC inside marks tag direction lists W Y Y' →
        ∀ {t t' : Finset (OldItem m q)} {N' : ℕ} {C₀ : ℝ} (cover : ∀ y ∈ Y, coverItems (contextSymbols S) C.toPacketAtlas clean hC y.1 y.2 ⊆ t)
        (cover' : ∀ l, ∀ y ∈ Y', coverItems (contextSymbols S) (C.backgroundAtlas l) true (fun _ => C.background_positive l) y.1 y.2 ⊆ t')
        (seed : ∀ i, PacketFlagEvaluation (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) (A.test i)) (last : ι → Bool → G.Lift) {H H₀ : RateThreshold m} (common : CommonFar A H)
        (marked : ∀ i (z : ℂ), (A.test i).InWindow H z.re → MarkedAt (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) (A.test i) (seed i).lift (last i) z)
        {size mass size' mass' : ι → Bool → Fin m → ℂ → ℝ}, (∀ i u, H₀.Ready (A.test i).path u → H.Ready (A.test i).path u) →
        ∀ (pmark : ι → Bool → Fin m → G.Lift), (∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).belowSide →
          H.Ready (A.test i).path z.re → SameGerms (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) sign j ((seed i).lift sign j) (pmark i sign j) ((A.test i).input z) ∧
            SameGerms (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) sign j (pmark i sign j) ((seed i).lift sign j) ((A.test i).input z)) →
        BandsRead C.toPacketAtlas clean A pmark t N' H c C₀ size mass →
        (∀ l, BandsRead (C.backgroundAtlas l) true A pmark t' N' H c C₀ size' mass') →
        (∀ i, TerminalCovered D path C clean hC inside marks tag direction lists (A.test i) (last i) Y Y' H) →
        (∀ t ∈ W.transitions, FringeServed C clean A pmark last H gain c (X t) t.sign t.band) →
        ∀ (cuts : WorkingCuts (listedCore (seriesCore G D path C clean hC inside marks) tag direction lists) W),
          (∀ t ht, cuts.truncation t ht = sourcePrefixTruncation ((listedCore (seriesCore G D path C clean hC inside marks) tag direction lists)).tree t.sign t.band t.prefixValues t.budget) →
          (∀ l sign j t ht matchAt, cuts.backgroundTruncation l sign j t ht matchAt =
            sourcePrefixTruncation (((listedCore (seriesCore G D path C clean hC inside marks) tag direction lists)).backgroundAtlas l).tree sign j 0 t.budget) →
          ∀ c₁, 1 ≤ c₁ → PointTransitions A (solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked)
            H₀ c₁ cuts := by
  obtain ⟨kept, ceil, stage⟩ := served_transitions_ceil D path C clean hC inside marks tag direction logs gain0 c0 low
  refine ⟨kept, ceil, fun N => ?_⟩
  choose X within hX using fun t => stage t N
  refine ⟨X, within, fun lists W words ι A Y Y' labels t₀ t' N' C₀ cover cover' seed last H H₀ common marked size mass size' mass' stronger pmark germs
    main back terminal nodes cuts mainCuts backCuts c₁ one => ?_⟩
  let memberCore := listedCore (seriesCore G D path C clean hC inside marks) tag direction lists
  have served (t : TransitionRequest m) (ht : t ∈ W.transitions) (H' : RateThreshold m)
      (weaker : ∀ i u, H'.Ready (A.test i).path u → H₀.Ready (A.test i).path u) (i : ι) (z : ℂ)
      (hz : z ∈ (A.test i).admittedRegion H' t.sign t.band .fringe) :
      TransitionServed D path C clean hC inside marks tag direction lists gain c (X t)
        (solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked i) z t := by
    have ready : H.Ready (A.test i).path z.re := stronger i _ (weaker i _ hz.2.2)
    have here : z ∈ ((A.test i).geometry.room t.sign t.band).belowSide := BandRoom.fringe_subset_belowSide _ hz.1
    have own (j : Fin m) (e : t.band.castSucc = j.castSucc) : z ∈ ((A.test i).geometry.room t.sign j).belowSide := by
      obtain rfl := Fin.castSucc_injective _ e
      exact here
    have next (j : Fin m) (e : t.band.succ = j.castSucc) : z ∈ ((A.test i).geometry.room t.sign j).belowSide := by
      have value : t.band.val + 1 = j.val := congrArg Fin.val e
      have lt : t.band.val + 1 < m := value.trans_lt j.isLt
      have same : (⟨t.band.val + 1, lt⟩ : Fin m) = j := Fin.ext value
      rw [← same]
      exact fringe_below_next (A.test i) lt hz.1
    have domain (α : PacketLabel m) := solvedEvaluation_domain D path C clean hC inside marks tag direction lists seed last common marked here
      (sign := t.sign) (α := α)
    have mainAt {α : PacketLabel m} (asked : (t.sign, α) ∈ Y) (below : ∀ j : Fin m, α.1 = j.castSucc → z ∈ ((A.test i).geometry.room t.sign j).belowSide) :=
      (domain α).1 (rawRep_of_germs (main_defined D path C clean hC inside marks tag direction lists c0 cover main terminal asked ready below here)
        fun j e => (germs i t.sign j z (below j e) ready).2)
    have backAt (l : Fin m) {α : PacketLabel m} (asked : (t.sign, α) ∈ Y')
        (needed : α.1 = Fin.last m → NewBackgroundLabel memberCore (PacketRequest.empty W.ordinary) W l t.sign α)
        (below : ∀ j : Fin m, α.1 = j.castSucc → z ∈ ((A.test i).geometry.room t.sign j).belowSide) :=
      (domain α).2 l (backgroundRawRep_of_germs l (back_defined D path C clean hC inside marks tag direction lists c0 (cover' l) (back l) terminal
        asked needed ready below here) fun j e => (germs i t.sign j z (below j e) ready).2)
    obtain ⟨scalar, backgrounds⟩ := nodes t ht i z hz.1 ready
    have same := germsServed_of_marks (last := last i) (germs i t.sign t.band z here ready).1
      fun h => (germs i t.sign ⟨t.band.val + 1, h⟩ z (fringe_below_next (A.test i) h hz.1) ready).1
    refine ⟨mainAt (labels.parent t ht) own, fun a ha => mainAt (labels.child t ht a ha) next, ?_, ?_,
      ⟨_, _, same, scalar⟩, fun l => ⟨_, _, same, backgrounds l⟩⟩
    · intro l _ a ha
      have mem := ((sourcePrefixTruncation (memberCore.backgroundAtlas l).tree t.sign t.band 0 t.budget).exact_terms a).mp ha
      exact backAt l (labels.zero_child t ht l a ha) (fun _ => Or.inl ⟨t, ht, List.not_mem_nil, a, mem.2, t.band, mem.1, rfl⟩) next
    · intro l _ _
      refine ⟨backAt l (labels.back_parent t ht) (fun h => ((Fin.castSucc_lt_last t.band).ne h).elim) own, fun a ha => ?_⟩
      have mem := ((sourcePrefixTruncation (memberCore.backgroundAtlas l).tree t.sign t.band t.prefixValues t.budget).exact_terms a).mp ha
      exact backAt l (labels.back_child t ht l a ha) (fun _ => Or.inr (Or.inr (Or.inl ⟨t, ht, List.not_mem_nil, rfl, a, mem.2, mem.1, rfl⟩))) next
  refine ⟨fun H' c' weaker le t ht => ?_, fun H' c' weaker le l sign j t ht matchAt => ?_, fun H' c' weaker le l sign j α t ht nz asked => ?_⟩
  · rw [mainCuts t ht]
    exact (hX t lists W words ι A _ H' c' (one.trans le) (served t ht H' weaker)).1
  · rw [backCuts l sign j t ht matchAt]
    obtain ⟨rfl, rfl, _⟩ := matches_cases matchAt
    exact (hX t lists W words ι A _ H' c' (one.trans le) (served t ht H' weaker)).2.1 l matchAt
  · obtain ⟨rfl, rfl, same⟩ := matches_cases asked.1
    obtain rfl := eq_of_heq same
    obtain ⟨U, _⟩ := (hX t lists W words ι A _ H' c' (one.trans le) (served t ht H' weaker)).2.2 l nz asked
    exact ⟨U⟩

/-- The transitions of an evaluated solved member with the canonical truncations. The old items of a transition are fixed with it.
Source: `03-separation.tex:91–147,1107–1115`; `04-calculus.tex:46–158,280–306,494–537,1005–1105`. -/
theorem exists_member_transitions (logs : ∀ sign j, C.logarithm sign j j = S.context.logarithm sign j j) {gain c : ℝ} (gain0 : 0 < gain)
    (c0 : 0 < c) (low : ∀ sign (j : Fin m), ∀ g ∈ closureValues (fullOwningSeeds P sign j), gain ≤ g) :
    ∃ kept : TransitionRequest m → Finset (OldItem m q), ∀ N : ℕ, ∃ X : TransitionRequest m → Finset (Demand m n k q),
      (∀ t, ∀ d ∈ X t, d.Within (kept t)) ∧
      ∀ (W : PacketRequest m n k b), (∀ w ∈ W.derivatives, w.length ≤ N) → ∀ (ι : Type) (A : ControlledPacketTests F b W ι)
        {Y Y' : Finset (Bool × PacketLabel m)}, TransitionLabels D path C clean hC inside marks tag direction lists W Y Y' →
        ∀ {t t' : Finset (OldItem m q)} {N' : ℕ} {C₀ : ℝ} (cover : ∀ y ∈ Y, coverItems (contextSymbols S) C.toPacketAtlas clean hC y.1 y.2 ⊆ t)
        (cover' : ∀ l, ∀ y ∈ Y', coverItems (contextSymbols S) (C.backgroundAtlas l) true (fun _ => C.background_positive l) y.1 y.2 ⊆ t')
        (seed : ∀ i, PacketFlagEvaluation solved (A.test i)) (last : ι → Bool → G.Lift) {H H₀ : RateThreshold m} (common : CommonFar A H)
        (marked : ∀ i (z : ℂ), (A.test i).InWindow H z.re → MarkedAt solved (A.test i) (seed i).lift (last i) z)
        {size mass size' mass' : ι → Bool → Fin m → ℂ → ℝ}, (∀ i u, H₀.Ready (A.test i).path u → H.Ready (A.test i).path u) →
        ∀ (pmark : ι → Bool → Fin m → G.Lift), (∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).belowSide →
          H.Ready (A.test i).path z.re → SameGerms solved sign j ((seed i).lift sign j) (pmark i sign j) ((A.test i).input z) ∧
            SameGerms solved sign j (pmark i sign j) ((seed i).lift sign j) ((A.test i).input z)) →
        BandsRead C.toPacketAtlas clean A pmark t N' H c C₀ size mass →
        (∀ l, BandsRead (C.backgroundAtlas l) true A pmark t' N' H c C₀ size' mass') →
        (∀ i, TerminalCovered D path C clean hC inside marks tag direction lists (A.test i) (last i) Y Y' H) →
        (∀ t ∈ W.transitions, FringeServed C clean A pmark last H gain c (X t) t.sign t.band) →
        ∀ (cuts : WorkingCuts solved W),
          (∀ t ht, cuts.truncation t ht = sourcePrefixTruncation (solved).tree t.sign t.band t.prefixValues t.budget) →
          (∀ l sign j t ht matchAt, cuts.backgroundTruncation l sign j t ht matchAt =
            sourcePrefixTruncation ((solved).backgroundAtlas l).tree sign j 0 t.budget) →
          ∀ c₁, 1 ≤ c₁ → PointTransitions A (solvedEvaluation D path C clean hC inside marks tag direction lists seed last common marked)
            H₀ c₁ cuts := by
  obtain ⟨kept, -, stage⟩ := exists_member_transitions_lists D path C clean hC inside marks tag direction logs gain0 c0 low
  exact ⟨kept, fun N => by obtain ⟨X, within, h⟩ := stage N; exact ⟨X, within, h lists⟩⟩

end Core

#print axioms BandEstimates.memberWithPrecisions
#print axioms BandEstimates.member
#print axioms exists_member_transitions
#print axioms exists_member_transitions_lists

end Hilbert16.CleanRoom.Series
