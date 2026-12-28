import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.MemberReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.NodePays
import Hilbert16.CleanRoom.Calculus.NodeSizes
import Hilbert16.CleanRoom.Calculus.OldDemands
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.OldTransitions
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.PlaceReads
import Hilbert16.CleanRoom.Calculus.RateDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SegmentTrials
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestComparison
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TrialPlaces
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.PrefixSupport
/-! # The bounds of two adjacent sheets over a fringe

Over a far point of a fringe the served old trials run through the inner sheet and through all points of the segment to the outer
one. The scales and the backgrounds at the inner sheet are those of its trial, so the rate has derivatives below a small power of the own
exponential. On the segment the old raw functions of the next band are bounded in its sizes, which are small against the own scale of
the band, and their defects lie below any power of its inverse exponential.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,223–241,839–869,889–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)
open scoped Topology

/-! ### The scales of a band -/

/-- Far out and below the side the scales of a band are below a small power of its own exponential.
Source: `02-flags.tex:389–404`; `03-separation.tex:114–147`; `04-calculus.tex:95–127`. -/
theorem exists_scales_small {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) {δ : ℝ} (δ0 : 0 < δ) (far : ℝ) :
    ∃ L, ∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).belowSide → Far (A.test i).path L z.re →
      far ≤ (((A.test i).geometry.determination sign j).scale j z).re ∧
      ∀ l, j ≤ l → ‖Complex.exp (((A.test i).geometry.determination sign j).logarithm l z)‖ ≤
        Real.exp (δ * (((A.test i).geometry.determination sign j).scale j z).re) := by
  obtain ⟨L₁, small⟩ := exists_log_small A (δ := δ / 2) (by positivity)
  obtain ⟨L₂, one⟩ := exists_log_small A one_pos
  obtain ⟨L₃, error⟩ := exists_error A one_pos
  refine ⟨max (max L₁ L₂) (max L₃ (max far 0)), fun i sign j z hz ready => ?_⟩
  obtain ⟨x1, hx⟩ := small i sign j z hz (ready.mono ((le_max_left _ _).trans (le_max_left _ _)))
  have own := (one i sign j z hz (ready.mono ((le_max_right _ _).trans (le_max_left _ _)))).2
  have err := error i sign j z hz.1 (ready.mono ((le_max_left _ _).trans (le_max_right _ _)))
  have level := ready.mono ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨?_, fun l hl => ?_⟩
  · have := (le_max_left far 0).trans (level.log j)
    linarith
  · rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have real := (abs_le.mp ((A.test i).geometry.angular_real sign j l z hl hz.1)).2
    have order : (A.test i).path.referenceLog l z.re ≤ (A.test i).path.referenceLog j z.re := by
      rcases hl.eq_or_lt with rfl | lt
      · exact le_rfl
      · have := (le_max_right far 0).trans (level.gap j l lt)
        linarith
    linarith

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}

section Definitions

variable (symbols : OwningDerivativeSymbols S.context) (A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool)

/-- The old transitions at some labels of one band and one budget, along a family of old tests at the clear points above the good contour
whose inputs lie in a given set, with their read terms. Source: `03-separation.tex:132–147`; `04-calculus.tex:95–109,280–306,494–537`. -/
def StepsRead {ι : Type} (T : ControlledPacketTests F (Fin.append b u) O ι) (mark next : ι → Bool → Fin m → Tag) (sign : Bool) (j : Fin m)
    (Z : Finset (Source m q × FlagExponent m)) (β : ℝ) (d : ℕ) (H : RateThreshold m) (K : ℝ) (Box : Set (ComplexSpace ((n + q) + k))) : Prop :=
  ∀ i, ∀ x ∈ Z, Source.At (j.val + 1) x.1 → x.2 ∈ readLabels symbols A₀ clean sign x.1 j.val → ∀ z, ClearPoint (T.test i) sign j z →
    ((T.test i).geometry.room sign j).good z.re < signedHeight sign z → ForwardTarget T H i z → (T.test i).input z ∈ Box →
    ∃ T' : PrefixTruncation (sourceAtlas symbols A₀ x.1).tree sign j (prefixOf j.castSucc x.2) β, (∀ a ∈ T'.terms, a < max 0 β + 1) ∧
      StepAt ((sourceAtlas symbols A₀ x.1).raw sign ⟨j.castSucc, prefixOf j.castSucc x.2⟩)
        (fun a => (sourceAtlas symbols A₀ x.1).raw sign (PacketLabel.child j (prefixOf j.castSucc x.2) a)) (S.context.logarithm sign j j)
        (readTerms clean x.1 (prefixOf j.castSucc x.2) T'.terms) (mark i sign j) (next i sign j) ((T.test i).input z) d
        (K * Real.exp (-β * (((T.test i).geometry.determination sign j).scale j z).re))

/-- The equations at a determination of the next band are within one half of an isomorphism also in the reading with all representatives. -/
theorem close_reading {sign : Bool} {j : Fin m} {L : Tag} {x : ComplexSpace ((n + q) + k)}
    (e : ∀ r, RepresentativeAt ((P.equation r).raw sign ⟨j.castSucc, 0⟩) L x) (close : EquationsClose P J sign j L x) :
    ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (fun x r => Reading.value (At := sourceAtlas symbols A₀) (sign := sign) (p := j.castSucc) (.equation r) 0 (.full L) x) x).comp
        (unknownInclusion n k q))‖ ≤ 1 / 2 := by
  have near : (fun x r => Reading.value (At := sourceAtlas symbols A₀) (sign := sign) (p := j.castSucc) (.equation r) 0 (.full L) x)
      =ᶠ[𝓝 x] fun x r => ((P.equation r).raw sign ⟨j.castSucc, 0⟩).value (e r).representative x := by
    have each (r : Fin q) := Reading.value_packet (symbols := symbols) (A := A₀) (s := .equation r)
      (α := (0 : Space j.castSucc.val)) (e r)
    filter_upwards [eventually_all.mpr each] with y hy
    exact funext hy
  rw [near.fderiv_eq]
  exact close e

/-- In a band the bounds of a source are those of its packet. -/
theorem source_bound {sign : Bool} {j : Fin m} {s : Source m q} {α : Space j.castSucc.val} {L : Tag} {x : ComplexSpace ((n + q) + k)} {d : ℕ}
    {size mass : ℝ} : LiftedBound ((sourceAtlas symbols A₀ s).raw sign ⟨j.castSucc, α⟩) L x d size mass ↔
      LiftedBound ((packetAtlas symbols A₀ s).raw sign ⟨j.castSucc, α⟩) L x d size mass := by
  rw [sourceAtlas_band]

/-- The segment of a node runs from the outer to the inner sheet. -/
theorem GraphNode.between_segment {sign : Bool} {j : Fin m} (g : GraphNode G sign j) (t : ℝ) : (g.toNode symbols A₀).between t g.point =
    segmentAt ((G.atDepth sign j.succ).graphInput g.outer.representative g.point)
      ((G.atDepth sign j.castSucc).graphInput g.inner.representative g.point) t := by
  have one : (G.atDepth sign j.succ).graphInput g.outer.representative g.point + (1 : ℝ) • direction (unknownCoordinate n k)
      (fun r z => (z : NodePoint symbols A₀ sign j).step r) (g.toNode symbols A₀) g.point =
        (G.atDepth sign j.castSucc).graphInput g.inner.representative g.point := congrFun (g.toNode_inner symbols A₀) g.point
  unfold segmentAt
  rw [← one, one_smul, add_sub_cancel_left]
  rfl

end Definitions

namespace SheetService

/-- At a sheet with a served trial the derivatives of the rate are below a small power of the own exponential.
Source: `02-flags.tex:33–71`; `04-calculus.tex:46–77,95–109,223–241`. -/
theorem exists_rate (X : SheetService G V mark branch J ρ O A N) (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j)
    {d : ℕ} {H : RateThreshold m} {M K p : ℝ} (flat : ∀ l, FlatPaid X.serving.actual X.old (S.context.backgroundAtlas l) d H M K p)
    (common : CommonFar X.serving.actual H) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ L, ∀ {C' : PacketCore G.Lift F n b} {a : X.Index} {z : ℂ}, X.Place a z → ∀ (seed : PacketFlagEvaluation C' (A.test (X.member a))),
      (∀ sign j l, C'.logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l)) →
      (∀ l, SameGermAt (C'.logarithm (X.trials.sign a) (X.trials.band a) l) (seed.lift (X.trials.sign a) (X.trials.band a))
        (mark (A.test (X.member a)).path.freeLog (X.trials.sign a) (X.trials.band a)) ((A.test (X.member a)).input z)) →
      H.Ready (A.test (X.member a)).path z.re →
      Far (A.test (X.member a)).path L z.re →
      ∀ (s : VectorRepresentativeAt (G.atDepth (X.trials.sign a) (X.trials.band a).castSucc)
          (mark (A.test (X.member a)).path.freeLog (X.trials.sign a) (X.trials.band a)) ((A.test (X.member a)).input z)),
        (X.serving.actual.test a).input z =
          (G.atDepth (X.trials.sign a) (X.trials.band a).castSucc).graphInput s.representative ((A.test (X.member a)).input z) →
        ∃ f : RepresentativeAt (S.context.logarithm (X.trials.sign a) (X.trials.band a) (X.trials.band a))
            (G.erase (mark (A.test (X.member a)).path.freeLog (X.trials.sign a) (X.trials.band a)))
            ((G.atDepth (X.trials.sign a) (X.trials.band a).castSucc).graphInput s.representative ((A.test (X.member a)).input z)),
          f.value = ((A.test (X.member a)).geometry.determination (X.trials.sign a) (X.trials.band a)).logarithm (X.trials.band a) z ∧
          ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d → ‖complexIndependentJet w (fun x => Complex.exp
              ((S.context.logarithm (X.trials.sign a) (X.trials.band a) (X.trials.band a)).value f.representative x))
            ((G.atDepth (X.trials.sign a) (X.trials.band a).castSucc).graphInput s.representative ((A.test (X.member a)).input z))‖ ≤
              Real.exp (ε * (((A.test (X.member a)).geometry.determination (X.trials.sign a) (X.trials.band a)).scale (X.trials.band a) z).re) := by
  choose δ δ0 far pay using fun x : Bool × Fin m => rate_payment S.context x.1 x.2 d ε0
  rcases isEmpty_or_nonempty (Bool × Fin m) with none | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun {_ a _} => (none.false (X.trials.sign a, X.trials.band a)).elim⟩
  · let δ₀ := Finset.univ.inf' ⟨x₀, Finset.mem_univ _⟩ δ
    have δ₀0 : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun x _ => δ0 x
    let far₀ := max (Finset.univ.sup' ⟨x₀, Finset.mem_univ _⟩ far) (max 0 (Real.log (max 1 M) / δ₀))
    obtain ⟨L, scales⟩ := exists_scales_small A δ₀0 far₀
    refine ⟨L, fun {C' a z} at' seed logs germ ready level s input => ?_⟩
    let sign := X.trials.sign a
    let j := X.trials.band a
    let T := A.test (X.member a)
    obtain ⟨distance, size⟩ := scales (X.member a) sign j z (Place.below_member X at') level
    let r := ((T.geometry.determination sign j).scale j z).re
    have r0 : 0 ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans distance
    have on := fun l => logarithm_on_sheet_at seed logs (Place.below_member X at').1 l (germ l) s
    choose f value using on
    have δle (x) : δ₀ ≤ δ x := Finset.inf'_le _ (Finset.mem_univ x)
    have weaker : Real.exp (δ₀ * r) ≤ Real.exp (δ (sign, j) * r) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (δle _) r0)
    have constant : M ≤ Real.exp (δ₀ * r) := by
      have h := ((le_max_right _ _).trans (le_max_right _ _)).trans distance
      rw [div_le_iff₀ δ₀0, mul_comm] at h
      exact (le_max_right 1 M).trans ((Real.log_le_iff_le_exp (by positivity)).mp h)
    have back (l : Fin m) : ∃ g : RepresentativeAt (S.context.background sign j l) (G.erase (mark T.path.freeLog sign j))
        ((G.atDepth sign j.castSucc).graphInput s.representative (T.input z)), ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d →
          ‖complexIndependentJet w ((S.context.background sign j l).value g.representative)
            ((G.atDepth sign j.castSucc).graphInput s.representative (T.input z))‖ ≤ M := by
      have h := flat l a sign j z (Place.admitted X at' common ready) (Place.off X at')
      rw [← S.context.background_raw_identity, input, old, ← erased] at h
      obtain ⟨g, bound⟩ := h
      exact ⟨g, fun w hw => (bound w hw).1⟩
    choose g bound using back
    have all := pay (sign, j) _ _ r f g (((Finset.le_sup' far (Finset.mem_univ _)).trans (le_max_left _ _)).trans distance)
      (fun l hl => by
        rw [value l]
        exact (size l hl).trans weaker)
      (fun l _ w hw => (bound l w hw).trans (constant.trans weaker))
    exact ⟨f j, value j, fun w hw => ((all w hw).2).trans_eq (by rw [neg_neg])⟩

/-- On the fringe of a band the old raw functions of the next band are, along the served trials, bounded by a small power of the own
exponential, for large side weights, and their defects are small and below any power of its inverse.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,943–1004`. -/
theorem exists_next_raws (X : SheetService G V mark branch J ρ O A N) (rooms : A.InAngularRooms) (low : m + 6 ≤ c.taylorOrder)
    (low' : m + 6 ≤ O.taylorOrder) {symbols : OwningDerivativeSymbols S.context} {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)}
    {clean : Bool} {t : Finset (OldItem m q)} {d : ℕ} {H : RateThreshold m} {κ K p : ℝ} (κ0 : 0 ≤ κ) (K0 : 0 < K) (p0 : 0 < p)
    (paid : SourcesPaid symbols A₀ clean X.serving.actual X.old t d H κ K p) (common : CommonFar X.serving.actual H)
    {δ α η : ℝ} (δ0 : 0 < δ) (α0 : 0 ≤ α) (η0 : 0 < η) (weight : 24 * (κ + 1) / δ ≤ c.minimumSideWeight) :
    ∃ L K', 0 ≤ K' ∧ ∀ e (h : (X.trials.band e).val + 1 < m),
      X.trials.point e ∈ ((A.test (X.member e)).geometry.room (X.trials.sign e) (X.trials.band e)).fringe →
      H.Ready (A.test (X.member e)).path (X.trials.point e).re → Far (A.test (X.member e)).path L (X.trials.point e).re →
      ∀ a ν, OldItem.raw a ν ∈ t → Source.At ((X.trials.band e).val + 1) a →
        ν ∈ readLabels symbols A₀ clean (X.trials.sign e) a ((X.trials.band e).val + 1) →
        LiftedBound ((sourceAtlas symbols A₀ a).raw (X.trials.sign e)
            ⟨(⟨(X.trials.band e).val + 1, h⟩ : Fin m).castSucc, prefixOf (⟨(X.trials.band e).val + 1, h⟩ : Fin m).castSucc ν⟩)
          (X.old e (X.trials.sign e) ⟨(X.trials.band e).val + 1, h⟩) (X.trials.input e) d
          (K' * Real.exp (δ * (((A.test (X.member e)).geometry.determination (X.trials.sign e) (X.trials.band e)).scale (X.trials.band e)
            (X.trials.point e)).re))
          (min η (K' * Real.exp (-α * (((A.test (X.member e)).geometry.determination (X.trials.sign e) (X.trials.band e)).scale
            (X.trials.band e) (X.trials.point e)).re))) := by
  have deep := X.order_large
  obtain ⟨L₁, K₁, K₁0, sizes⟩ := X.serving.exists_next_sizes (by obtain ⟨p, le, h⟩ := rooms; exact ⟨p, le, fun e => h (X.member e)⟩) deep low low' κ0 δ0 weight
  obtain ⟨L₂, K₂, K₂0, defects⟩ := X.serving.exists_next_defects deep low low' p0 α0
  obtain ⟨L₃, small⟩ := exists_defects_small X.serving.actual X.serving.angular (by omega) p0 (div_pos η0 K0)
  refine ⟨max L₁ (max L₂ L₃), max (Real.exp K₁) (K * K₂), (Real.exp_pos _).le.trans (le_max_left _ _),
    fun e h hz ready far a ν ha here hν => ?_⟩
  have next := X.serving.next e h hz
  have base := X.serving.admitted common e ready
  have bound := paid a e (X.trials.sign e) ⟨(X.trials.band e).val + 1, h⟩ _ (mem_itemLabels ha here hν) (X.trials.point e)
    ⟨next.1, base.2.1, base.2.2⟩ next.2
  rw [X.serving.input_point] at bound
  refine bound.mono le_rfl ?_ (le_min ?_ ?_)
  · refine (Real.exp_le_exp.mpr (sizes e h hz (far.mono (le_max_left _ _)))).trans ?_
    rw [Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · refine (mul_le_mul_of_nonneg_left (small e _ _ _ next.1.1
      ((X.serving.shares e).far (far.mono ((le_max_right _ _).trans (le_max_right _ _))))) K0.le).trans_eq ?_
    field_simp
  · refine (mul_le_mul_of_nonneg_left (defects e h hz (far.mono ((le_max_left _ _).trans (le_max_right _ _)))) K0.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Two adjacent sheets over a far point of a fringe, with the bounds which pay the demands of their node.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,223–241,839–869,889–1004`. -/
theorem exists_fringe_reads (X : SheetService G V mark branch J ρ O A (N + 1)) (rules : GraphRules G)
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j) (rooms : A.InAngularRooms) (low : m + 6 ≤ c.taylorOrder)
    (low' : m + 6 ≤ O.taylorOrder) {symbols : OwningDerivativeSymbols S.context} {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)}
    {clean : Bool} {t : Finset (OldItem m q)} {d : ℕ} (le : N ≤ d) {H : RateThreshold m} {κ K p : ℝ} (κ0 : 0 ≤ κ) (K0 : 0 < K) (p0 : 0 < p)
    (paid : SourcesPaid symbols A₀ clean X.serving.actual X.old t d H κ K p) (common : CommonFar X.serving.actual H)
    (equations : ∀ r, OldItem.raw (.equation r) 0 ∈ t) {M K₀ p₀ : ℝ}
    (flat : ∀ l, FlatPaid X.serving.actual X.old (S.context.backgroundAtlas l) d H M K₀ p₀) {c₀ η : ℝ} (η0 : 0 < η)
    (regular : RegularBelow S J c₀ η) {δ α : ℝ} (δ0 : 0 < δ) (α0 : 0 ≤ α) (weight : 24 * (κ + 1) / δ ≤ c.minimumSideWeight)
    (sign : Bool) (j : Fin m) (h : j.val + 1 < m) {next : X.Index → Bool → Fin m → Tag}
    (follows : ∀ a, next a sign j = X.old a sign ⟨j.val + 1, h⟩) {Z₁ : Finset (Source m q × FlagExponent m)} {β₁ K₁ : ℝ}
    (owners : ∀ l im, (Source.symbol j l im, 0) ∈ Z₁)
    (roots : StepsRead symbols A₀ clean X.serving.actual X.old next sign j Z₁ β₁ d H K₁ (Set.range X.trials.input)) :
    ∃ L K', ∀ {C' : PacketCore G.Lift F n b} (seed : ∀ i, PacketFlagEvaluation C' (A.test i)),
      (∀ sign j l, C'.logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l)) →
      ∀ i z, z ∈ ((A.test i).geometry.room sign j).fringe → X.far.Ready (A.test i).path z.re → H.Ready (A.test i).path z.re →
        Far (A.test i).path L z.re →
        (∀ l, SameGermAt (C'.logarithm sign j l) ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z)) →
        ∃ g : GraphNode G sign j, g.point = (A.test i).input z ∧ g.lift = mark (A.test i).path.freeLog sign j ∧
          g.nextLift = mark (A.test i).path.freeLog sign ⟨j.val + 1, h⟩ ∧
          (g.toNode symbols A₀).scale = (((A.test i).geometry.determination sign j).scale j z).re ∧
          (∀ Y : Finset (Source m q × FlagExponent m), (∀ x ∈ Y, OldItem.raw x.1 x.2 ∈ t) → NodeReads symbols A₀ clean g J Y N δ α c₀ K') ∧
          ∀ (Z : Finset (Source m q × FlagExponent m)) (β K₂ : ℝ), StepsRead symbols A₀ clean X.serving.actual X.old next sign j Z β d H K₂ (Set.range X.trials.input) →
            NodeTransitions symbols A₀ clean g Z β N K₂ := by
  have deep := X.order_large
  obtain ⟨L₁, rate⟩ := X.exists_rate erased flat common δ0
  obtain ⟨L₂, K₂, K₂0, nextRaws⟩ := X.exists_next_raws rooms low low' κ0 K0 p0 paid common δ0 α0 η0 weight
  obtain ⟨L₃, small⟩ := exists_defects_small X.serving.actual X.serving.angular (by omega) p0 (div_pos η0 K0)
  let j' : Fin m := ⟨j.val + 1, h⟩
  refine ⟨max L₁ (max L₂ L₃), max 1 (max X.size K₂), fun {C'} seed logs i z hz far ready level germ => ?_⟩
  let φ := (A.test i).path.freeLog
  let y := (A.test i).input z
  let r := (((A.test i).geometry.determination sign j).scale j z).re
  have below := BandRoom.fringe_subset_belowSide _ hz
  have belowNext := fringe_below_next (A.test i) h hz
  have height : 0 < signedHeight sign z := by
    have start := hz.1.1
    have collar := ((A.test i).geometry.room sign j).collar_small z.re start
    have width := ((A.test i).geometry.room sign j).collar_positive z.re start
    linarith [hz.2.1]
  obtain ⟨s, jets, close, inner⟩ := X.sheet i sign j z below height far
  obtain ⟨s', jets', _, _⟩ := X.sheet i sign j' z belowNext height far
  let x := (G.atDepth sign j.castSucc).graphInput s.representative y
  let x' := (G.atDepth sign j'.castSucc).graphInput s'.representative y
  have zeroLabel (sign : Bool) (d : ℕ) (r : Fin q) : (0 : FlagExponent m) ∈ readLabels symbols A₀ clean sign (.equation r) d :=
    ⟨zero_reached _ _ _, (nonnegExponents m).zero_mem⟩
  -- the inner sheet
  obtain ⟨f, value, rates, trans, innerRegular⟩ : ∃ f : RepresentativeAt (S.context.logarithm sign j j) (G.erase (mark φ sign j)) x,
      f.value = ((A.test i).geometry.determination sign j).logarithm j z ∧
      (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ d →
        ‖complexIndependentJet w (fun x => Complex.exp ((S.context.logarithm sign j j).value f.representative x)) x‖ ≤ Real.exp (δ * r)) ∧
      (∀ (Z : Finset (Source m q × FlagExponent m)) (β K₂ : ℝ), StepsRead symbols A₀ clean X.serving.actual X.old next sign j Z β d H K₂ (Set.range X.trials.input) →
        ∀ x₀ ∈ Z, Source.At (j.val + 1) x₀.1 → x₀.2 ∈ readLabels symbols A₀ clean sign x₀.1 j.val →
          ∃ T' : PrefixTruncation (sourceAtlas symbols A₀ x₀.1).tree sign j (prefixOf j.castSucc x₀.2) β, (∀ a ∈ T'.terms, a < max 0 β + 1) ∧
            StepAt ((sourceAtlas symbols A₀ x₀.1).raw sign ⟨j.castSucc, prefixOf j.castSucc x₀.2⟩)
              (fun a => (sourceAtlas symbols A₀ x₀.1).raw sign (PacketLabel.child j (prefixOf j.castSucc x₀.2) a)) (S.context.logarithm sign j j)
              (readTerms clean x₀.1 (prefixOf j.castSucc x₀.2) T'.terms) (G.erase (mark φ sign j)) (G.erase (mark φ sign j')) x d
              (K₂ * Real.exp (-β * r))) ∧
      c₀ ≤ ‖zeroJacobian symbols A₀ sign j.castSucc (.full (G.erase (mark φ sign j))) x‖ := by
    obtain ⟨a, rfl, rfl, rfl, rfl, input⟩ := inner
    have here : X.Place a (X.trials.point a) := Or.inl rfl
    have input' := (X.serving.input_point a).trans input
    obtain ⟨f, value, rates⟩ := rate here (seed _) logs germ ready (level.mono (le_max_left _ _)) s input'
    have same := X.same_logarithms erased here (seed _) logs germ s input'
    refine ⟨f, value, rates, fun Z β K₂ steps x₀ hx at' hν => ?_, ?_⟩
    · obtain ⟨T', bounded, step⟩ := steps a x₀ hx at' hν (X.trials.point a) (X.serving.clearPoint a) (X.serving.above a _ hz.2.1)
        (X.serving.target_of_ready common a ready) ⟨a, (X.serving.input_point a).symm⟩
      refine ⟨T', bounded, ?_⟩
      have scale : ((X.serving.actual.test a).geometry.determination (X.trials.sign a) (X.trials.band a)).scale (X.trials.band a) (X.trials.point a) =
        ((A.test (X.member a)).geometry.determination (X.trials.sign a) (X.trials.band a)).scale (X.trials.band a) (X.trials.point a) :=
          congrArg Complex.exp (same _)
      rw [input', follows, old, ← erased, ← erased, scale] at step
      exact step
    · have bound (r : Fin q) := paid (.equation r) a (X.trials.sign a) (X.trials.band a) _
        (mem_itemLabels (equations r) trivial (zeroLabel _ _ r)) (X.trials.point a) (Place.admitted X here common ready) (Place.off X here)
      rw [input', old, ← erased, prefixOf_zero] at bound
      rw [← erased] at close
      refine regular.at_point symbols A₀ (fun r => ((source_bound symbols A₀).mp (bound r)).choose) close fun r l => ?_
      refine (((bound r).reading (At := sourceAtlas symbols A₀) (s := .equation r)).2 [] (Nat.zero_le _)).2 (unknownCoordinate n k l) |>.trans ?_
      refine (mul_le_mul_of_nonneg_left (small a _ _ _ (Place.below X here).1
        ((X.serving.shares a).far (level.mono ((le_max_right _ _).trans (le_max_right _ _))))) K0.le).trans_eq ?_
      field_simp
  -- the segment
  have segment : ∀ t₀ ∈ Icc (0 : ℝ) 1, EquationsClose P J sign j' (G.erase (mark φ sign j')) (segmentAt x' x t₀) ∧
      ∀ a ν, OldItem.raw a ν ∈ t → Source.At (j.val + 1) a → ν ∈ readLabels symbols A₀ clean sign a (j.val + 1) →
        LiftedBound ((sourceAtlas symbols A₀ a).raw sign ⟨j'.castSucc, prefixOf j'.castSucc ν⟩) (G.erase (mark φ sign j')) (segmentAt x' x t₀) d
          (K₂ * Real.exp (δ * r)) (min η (K₂ * Real.exp (-α * r))) := fun t₀ ht => by
    obtain ⟨close', a, rfl, rfl, rfl, rfl, input⟩ := X.segment i sign j h z hz far s s' t₀ ht
    refine ⟨by rw [erased]; exact close', fun a' ν ha at' hν => ?_⟩
    have bound := nextRaws a h hz ready (level.mono ((le_max_left _ _).trans (le_max_right _ _))) a' ν ha at' hν
    rw [input, old, ← erased] at bound
    exact bound
  have zeroAt (t₀ : ℝ) (ht : t₀ ∈ Icc (0 : ℝ) 1) (r₀ : Fin q) : LiftedBound ((sourceAtlas symbols A₀ (.equation r₀)).raw sign ⟨j'.castSucc, 0⟩)
      (G.erase (mark φ sign j')) (segmentAt x' x t₀) d (K₂ * Real.exp (δ * r)) (min η (K₂ * Real.exp (-α * r))) := by
    have bound := (segment t₀ ht).2 _ _ (equations r₀) trivial (zeroLabel _ _ r₀)
    rwa [prefixOf_zero] at bound
  let g : GraphNode G sign j := ⟨y, mark φ sign j, mark φ sign j', s, s', f⟩
  have innerPoint : (g.toNode symbols A₀).inner g.point = x := by rw [GraphNode.toNode_inner]
  have scale : (g.toNode symbols A₀).scale = r := congrArg (fun v => (Complex.exp v).re) value
  have between (t₀ : ℝ) : (g.toNode symbols A₀).between t₀ g.point = segmentAt x' x t₀ := g.between_segment symbols A₀ t₀
  have K₂le : K₂ ≤ max 1 (max X.size K₂) := (le_max_right _ _).trans (le_max_right _ _)
  have sizeLe : X.size ≤ max 1 (max X.size K₂) := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨g, rfl, rfl, rfl, scale, fun Y listed => ?_, fun Z β K₂ steps x₀ hx at' hν => ?_⟩
  · refine ⟨⟨fun l im => ?_, fun r₀ => rules.solves symbols A₀ s r₀, fun r₀ => rules.solves symbols A₀ s' r₀⟩,
      fun w hw => (jets w hw).trans sizeLe, fun w hw => (jets' w hw).trans sizeLe, fun w hw => ?_, fun x₀ hx at' hν t₀ ht => ?_, ?_,
      fun t₀ ht => ?_, fun t₀ ht => ?_⟩
    · obtain ⟨T', _, r₀, _⟩ := trans Z₁ β₁ K₁ roots _ (owners l im) (Nat.lt_succ_self _) ⟨zero_reached _ _ _, (firstExponents j).zero_mem⟩
      have mem := Reading.mem_full (At := sourceAtlas symbols A₀) (sign := sign) (p := j.castSucc) r₀
      rwa [prefixOf_zero] at mem
    · rw [innerPoint, scale]
      exact (rates w (hw.trans le)).trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
    · rw [between, scale]
      exact ((segment t₀ ht).2 _ _ (listed x₀ hx) at' hν).mono le (mul_le_mul_of_nonneg_right K₂le (Real.exp_pos _).le)
        ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right K₂le (Real.exp_pos _).le))
    · rw [innerPoint]
      exact innerRegular
    · rw [between]
      refine regular.at_point symbols A₀ (j := j') (fun r₀ => ((source_bound symbols A₀ (j := j')).mp (zeroAt t₀ ht r₀)).choose)
        (segment t₀ ht).1 fun r₀ l => ?_
      exact ((((zeroAt t₀ ht r₀).reading (At := sourceAtlas symbols A₀) (s := .equation r₀)).2 [] (Nat.zero_le _)).2
        (unknownCoordinate n k l)).trans (min_le_left _ _)
    · rw [between]
      exact close_reading symbols A₀ (j := j') (fun r₀ => ((source_bound symbols A₀ (j := j')).mp (zeroAt t₀ ht r₀)).choose)
        (segment t₀ ht).1
  · obtain ⟨T', bounded, parent, child, log, bound⟩ := trans Z β K₂ steps x₀ hx at' hν
    rw [scale]
    have move : ∀ (x₁ : ComplexSpace ((n + q) + k)), x₁ = x → ∀ (parent : RepresentativeAt ((sourceAtlas symbols A₀ x₀.1).raw sign
          ⟨j.castSucc, prefixOf j.castSucc x₀.2⟩) (G.erase (mark φ sign j)) x)
        (child : ∀ a : readTerms clean x₀.1 (prefixOf j.castSucc x₀.2) T'.terms, RepresentativeAt ((sourceAtlas symbols A₀ x₀.1).raw sign
          (PacketLabel.child j (prefixOf j.castSucc x₀.2) a.val)) (G.erase (mark φ sign j')) x)
        (log : RepresentativeAt (S.context.logarithm sign j j) (G.erase (mark φ sign j)) x),
        (∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
          ‖complexIndependentJet w (fun y => ((sourceAtlas symbols A₀ x₀.1).raw sign ⟨j.castSucc, prefixOf j.castSucc x₀.2⟩).value
              parent.representative y - ∑ a : readTerms clean x₀.1 (prefixOf j.castSucc x₀.2) T'.terms,
                Complex.exp (-(a.val : ℂ) * Complex.exp ((S.context.logarithm sign j j).value log.representative y)) *
                  ((sourceAtlas symbols A₀ x₀.1).raw sign (PacketLabel.child j (prefixOf j.castSucc x₀.2) a.val)).value
                    (child a).representative y) x‖ ≤ K₂ * Real.exp (-β * r)) →
        x₁ = (g.toNode symbols A₀).inner g.point →
        ∃ T : Finset ℝ, (g.toNode symbols A₀).Between clean x₀.1 x₀.2 β (max 0 β + 1) T ∧
          SmoothAt ((g.toNode symbols A₀).cutRemainder x₀.1 x₀.2 T) ((g.toNode symbols A₀).inner g.point) ∧
          ∀ w : List (ComplexDerivativeSlot ((n + q) + k)), w.length ≤ N →
            ‖complexIndependentJet w ((g.toNode symbols A₀).cutRemainder x₀.1 x₀.2 T) ((g.toNode symbols A₀).inner g.point)‖ ≤
              K₂ * Real.exp (-β * r) := by
      rintro _ rfl parent child log bound e
      revert parent child log bound
      rw [e]
      exact fun parent child log bound => transition_read g hν T' bounded parent child log bound
    exact move x rfl parent child log (fun w hw => bound w (hw.trans le)) innerPoint.symm

end SheetService

#print axioms exists_scales_small
#print axioms SheetService.exists_rate
#print axioms SheetService.exists_next_raws
#print axioms SheetService.exists_fringe_reads

end Hilbert16.CleanRoom.Series
