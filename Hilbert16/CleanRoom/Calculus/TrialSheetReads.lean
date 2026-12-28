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
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.NormalizationGrowth
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SheetDemands
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TrialPlaces
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.PrefixSupport
/-! # The sheets above the real ray are read

A served trial through a point of a sheet carries the payments of the old answers to the sheet: the old raw functions are bounded there
in the sizes of the new bands. With the closeness of the equations and their small defects the sheet is read.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,223–241,839–869,905–977`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

variable (S) in
/-- The Jacobian of the equations is above a number where their real derivative is within one half of an isomorphism and their
conjugate derivatives are below another number. Source: `04-calculus.tex:210–220,839–869,943–977`. -/
def RegularBelow (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) (c η : ℝ) : Prop :=
  ∀ (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (sign : Bool)
    (p : Fin (m + 1)) (ρ : Reading (sourceAtlas symbols A) sign p) (x : ComplexSpace ((n + q) + k))
    (f : ComplexSpace ((n + q) + k) → ComplexSpace q), (∀ r, Reading.value (.equation r) 0 ρ =ᶠ[𝓝 x] fun x => f x r) →
    DifferentiableAt ℝ f x →
    ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp ((fderiv ℝ f x).comp (unknownInclusion n k q))‖ ≤ 1 / 2 →
    (∀ r l, ‖wirtBar (unknownCoordinate n k l) (Reading.value (.equation r) 0 ρ) x‖ ≤ η) →
    c ≤ ‖zeroJacobian symbols A sign p ρ x‖

variable (S) in
theorem exists_regularBelow (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) : ∃ c > 0, ∃ η > 0, RegularBelow S J c η := exists_regular S J

/-- The Jacobian at a point where the equations are close to an isomorphism and have small defects.
Source: `04-calculus.tex:839–869,943–977`. -/
theorem RegularBelow.at_point {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {c η : ℝ} (h : RegularBelow S J c η)
    (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) {sign : Bool} {j : Fin m} {L : Tag}
    {x : ComplexSpace ((n + q) + k)} (e : ∀ r, RepresentativeAt ((P.equation r).raw sign ⟨j.castSucc, 0⟩) L x)
    (close : EquationsClose P J sign j L x) (small : ∀ r l, ‖wirtBar (unknownCoordinate n k l)
      (Reading.value (At := sourceAtlas symbols A) (sign := sign) (p := j.castSucc) (.equation r) 0 (.full L)) x‖ ≤ η) :
    c ≤ ‖zeroJacobian symbols A sign j.castSucc (.full L) x‖ := by
  refine h symbols A sign j.castSucc (.full L) x (fun X c => ((P.equation c).raw sign ⟨j.castSucc, 0⟩).value (e c).representative X)
    (fun r => ?_) ?_ (close e) small
  · exact Reading.value_packet (symbols := symbols) (A := A) (s := .equation r) (α := (0 : Space j.castSucc.val)) (e r)
  · exact differentiableAt_pi.mpr fun r => (LiftedBound.smooth_value _ (e r)).differentiableAt (by simp)

section Service

variable {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}

namespace SheetService

/-- The old marks of the trials. -/
def old (X : SheetService G V mark branch J ρ O A N) (a : X.Index) : Bool → Fin m → Tag := V.mark (A.test (X.member a)).path.freeLog

/-- The points of a served test which are read: the point of its trial, and in the first band the real point below it.
Source: `03-separation.tex:276–277`; `04-calculus.tex:46–77,233–241`. -/
def Place (X : SheetService G V mark branch J ρ O A N) (a : X.Index) (z : ℂ) : Prop :=
  z = X.trials.point a ∨ (X.trials.band a).val = 0 ∧ z = ((X.trials.point a).re : ℂ)

section Place

variable (X : SheetService G V mark branch J ρ O A N) {a : X.Index} {z : ℂ}

theorem Place.re (h : X.Place a z) : z.re = (X.trials.point a).re := by
  rcases h with rfl | ⟨_, rfl⟩ <;> simp

/-- The real point below a trial of the first band lies in the first room. -/
theorem real_below {n' : ℕ} {b' : Space n'} {W' : PacketRequest m n' k b'} (T : PacketTest F n' b' W') {sign : Bool} {j : Fin m} (first : j.val = 0)
    {t : ℝ} (start : (T.geometry.room sign j).start < t) : (t : ℂ) ∈ (T.geometry.room sign j).belowSide := by
  have order := (T.geometry.room sign j).ordered t start
  have collar := (T.geometry.room sign j).collar_small t start
  have width := (T.geometry.room sign j).collar_positive t start
  have side := (T.geometry.room sign j).side_positive t start
  refine ⟨T.geometry.root_ray j first sign t start, ?_⟩
  have zero : signedHeight sign (t : ℂ) = 0 := by simp [signedHeight]
  rw [zero, Complex.ofReal_re]
  linarith [order.2.1]

theorem Place.below (h : X.Place a z) : z ∈ ((X.serving.actual.test a).geometry.room (X.trials.sign a) (X.trials.band a)).belowSide := by
  rcases h with rfl | ⟨first, rfl⟩
  · exact X.serving.usable a
  · exact real_below _ first (X.serving.usable a).1.1

theorem Place.below_member (h : X.Place a z) : z ∈ ((A.test (X.member a)).geometry.room (X.trials.sign a) (X.trials.band a)).belowSide := by
  rcases h with rfl | ⟨first, rfl⟩
  · exact X.trials.usable a
  · exact real_below _ first (X.trials.usable a).1.1

theorem Place.admitted (h : X.Place a z) {H : RateThreshold m} (common : CommonFar X.serving.actual H)
    (ready : H.Ready (A.test (X.member a)).path z.re) :
    z ∈ (X.serving.actual.test a).admittedRegion H (X.trials.sign a) (X.trials.band a) .band := by
  have base := X.serving.admitted common a (by rw [← h.re]; exact ready)
  exact ⟨h.below, by rw [h.re]; exact base.2.1, by rw [h.re]; exact base.2.2⟩

theorem Place.off (h : X.Place a z) : OffCollars (X.serving.actual.test a).geometry (X.trials.sign a) (X.trials.band a) z := by
  rcases h with rfl | ⟨first, rfl⟩
  · exact X.serving.off_collars a
  · intro p lt
    have := Fin.lt_def.mp lt
    omega

/-- With the same logarithms the served size of the band is at most one more than the new one. -/
theorem Place.size (h : X.Place a z)
    (same : ((X.serving.actual.test a).geometry.determination (X.trials.sign a) (X.trials.band a)).logarithm (X.trials.band a) z =
      ((A.test (X.member a)).geometry.determination (X.trials.sign a) (X.trials.band a)).logarithm (X.trials.band a) z) :
    ownSize (X.serving.actual.test a) (X.trials.sign a) (X.trials.band a) z ≤
      ownSize (A.test (X.member a)) (X.trials.sign a) (X.trials.band a) z + 1 := by
  classical
  rcases h with rfl | ⟨first, rfl⟩
  · exact X.serving.ownSize_le a same
  · have none (P : FreePath F) : P.enteringExceptional (X.trials.band a) = 0 := by simp [FreePath.enteringExceptional, first]
    have scale : ((X.serving.actual.test a).geometry.determination (X.trials.sign a) (X.trials.band a)).scale (X.trials.band a) _ =
      ((A.test (X.member a)).geometry.determination (X.trials.sign a) (X.trials.band a)).scale (X.trials.band a) _ := congrArg Complex.exp same
    simp only [ownSize, none, ite_self, scale]
    linarith

end Place

/-- The served test of a trial through an input over which a sheet has the determination of the new test has the logarithms of the new
test at the point. Source: `02-flags.tex:352–364`; `04-calculus.tex:46–57,95–109,223–241`. -/
theorem same_logarithms (X : SheetService G V mark branch J ρ O A N) (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j)
    {K : PacketCore G.Lift F n b} {a : X.Index} {z : ℂ} (at' : X.Place a z) (seed : PacketFlagEvaluation K (A.test (X.member a)))
    (logs : ∀ sign j l, K.logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l))
    (germ : ∀ l, SameGermAt (K.logarithm (X.trials.sign a) (X.trials.band a) l) (seed.lift (X.trials.sign a) (X.trials.band a))
      (mark (A.test (X.member a)).path.freeLog (X.trials.sign a) (X.trials.band a)) ((A.test (X.member a)).input z))
    (s : VectorRepresentativeAt (G.atDepth (X.trials.sign a) (X.trials.band a).castSucc)
      (mark (A.test (X.member a)).path.freeLog (X.trials.sign a) (X.trials.band a)) ((A.test (X.member a)).input z))
    (input : (X.serving.actual.test a).input z =
      (G.atDepth (X.trials.sign a) (X.trials.band a).castSucc).graphInput s.representative ((A.test (X.member a)).input z))
    (l : Fin m) : ((X.serving.actual.test a).geometry.determination (X.trials.sign a) (X.trials.band a)).logarithm l z =
      ((A.test (X.member a)).geometry.determination (X.trials.sign a) (X.trials.band a)).logarithm l z := by
  have on := fun s => logarithm_on_sheet_at seed logs (Place.below_member X at').1 l (germ l) s
  rw [erased] at on
  obtain ⟨f, value⟩ := on s
  have inside := (Place.below X at').1
  obtain ⟨r⟩ := exists_representative ((X.serving.seed a).logarithm (X.trials.sign a) (X.trials.band a) l) inside
  have value' := (evaluation_jet ((X.serving.seed a).logarithm (X.trials.sign a) (X.trials.band a) l) inside r []).symm.trans
    ((X.serving.seed a).logarithm_identity (X.trials.sign a) (X.trials.band a) l z inside)
  have lift : ((X.serving.seed a).logarithm (X.trials.sign a) (X.trials.band a) l).lift =
      V.mark (A.test (X.member a)).path.freeLog (X.trials.sign a) (X.trials.band a) := by
    rw [(X.serving.seed a).logarithm_lift, X.serving.lifts a]
    rfl
  rw [← value, ← value']
  revert r
  rw [lift, input]
  have chart : V.chart.logarithm = S.context.logarithm := V.logarithm
  generalize V.chart.logarithm = log at chart
  subst chart
  exact fun r _ => (S.context.logarithm (X.trials.sign a) (X.trials.band a) l).overlap r.representative f.representative
    (r.same_lift.trans f.same_lift.symm) ⟨r.contains, f.contains⟩

variable (symbols : OwningDerivativeSymbols S.context) (A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool)

/-- At the places of the trials the old raw functions among some items are bounded by a size of the new band, and their defects by
those of the new band, as soon as the logarithms are the same. Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127`. -/
def Placed (X : SheetService G V mark branch J ρ O A N) (t : Finset (OldItem m q)) (d : ℕ) (H : RateThreshold m)
    (size : ι → Bool → Fin m → ℂ → ℝ) (K p : ℝ) : Prop :=
  ∀ a z, X.Place a z → H.Ready (A.test (X.member a)).path z.re →
    (∀ l, ((X.serving.actual.test a).geometry.determination (X.trials.sign a) (X.trials.band a)).logarithm l z =
      ((A.test (X.member a)).geometry.determination (X.trials.sign a) (X.trials.band a)).logarithm l z) →
    ∀ a' ν, OldItem.raw a' ν ∈ t → Source.At (X.trials.band a).val a' →
      ν ∈ readLabels symbols A₀ clean (X.trials.sign a) a' (X.trials.band a).val →
      LiftedBound ((sourceAtlas symbols A₀ a').raw (X.trials.sign a) ⟨(X.trials.band a).castSucc, prefixOf (X.trials.band a).castSucc ν⟩)
        (X.old a (X.trials.sign a) (X.trials.band a)) ((X.serving.actual.test a).input z) d
        (size (X.member a) (X.trials.sign a) (X.trials.band a) z)
        (K * defectSize ((A.test (X.member a)).geometry.determination (X.trials.sign a) (X.trials.band a)) (X.trials.band a) p z)

variable {symbols A₀ clean}

/-- The payments of the old sources are bounds at the places of the trials.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127`. -/
theorem placed_of_paid (X : SheetService G V mark branch J ρ O A N) {t : Finset (OldItem m q)} {d : ℕ} {H : RateThreshold m} {κ K p : ℝ}
    (κ0 : 0 ≤ κ) (paid : SourcesPaid symbols A₀ clean X.serving.actual X.old t d H κ K p) (common : CommonFar X.serving.actual H) :
    X.Placed symbols A₀ clean t d H (fun i sign j z => Real.exp (κ * ownSize (A.test i) sign j z + κ)) K p :=
  fun a z at' ready same a' _ ha here hν => by
    refine (paid a' a (X.trials.sign a) (X.trials.band a) _ (mem_itemLabels ha here hν) z (Place.admitted X at' common ready)
      (Place.off X at')).mono le_rfl (Real.exp_le_exp.mpr ?_) (le_of_eq ?_)
    · exact (mul_le_mul_of_nonneg_left (Place.size X at' (same _)) κ0).trans_eq (by rw [mul_add, mul_one])
    · rw [defectSize_congr same]

/-- A sheet over a place through which the served test runs is read when the equations are close to an isomorphism there and their
defects are small. Source: `04-calculus.tex:46–77,95–127,223–241,839–869,905–977`. -/
theorem read_at (X : SheetService G V mark branch J ρ O A (N + 1)) (rules : GraphRules G)
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j) {t t₀ : Finset (OldItem m q)} {H : RateThreshold m}
    {size size₀ : ι → Bool → Fin m → ℂ → ℝ} {K K₀ p p₀ c₀ η C : ℝ} (placed : X.Placed symbols A₀ clean t N H size K p)
    (placed₀ : X.Placed symbols A₀ clean t₀ 0 H size₀ K₀ p₀) (equations : ∀ r, OldItem.raw (.equation r) 0 ∈ t₀)
    (regular : RegularBelow S J c₀ η) {K' : PacketCore G.Lift F n b} {a : X.Index} {z : ℂ} (at' : X.Place a z)
    (seed : PacketFlagEvaluation K' (A.test (X.member a)))
    (logs : ∀ sign j l, K'.logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l))
    (germ : ∀ l, SameGermAt (K'.logarithm (X.trials.sign a) (X.trials.band a) l) (seed.lift (X.trials.sign a) (X.trials.band a))
      (mark (A.test (X.member a)).path.freeLog (X.trials.sign a) (X.trials.band a)) ((A.test (X.member a)).input z)) (ready : H.Ready (A.test (X.member a)).path z.re)
    (small : K₀ * defectSize ((A.test (X.member a)).geometry.determination (X.trials.sign a) (X.trials.band a)) (X.trials.band a) p₀ z ≤ η)
    (s : VectorRepresentativeAt (G.atDepth (X.trials.sign a) (X.trials.band a).castSucc)
      (mark (A.test (X.member a)).path.freeLog (X.trials.sign a) (X.trials.band a)) ((A.test (X.member a)).input z))
    (input : (X.serving.actual.test a).input z =
      (G.atDepth (X.trials.sign a) (X.trials.band a).castSucc).graphInput s.representative ((A.test (X.member a)).input z))
    (jets : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N + 1 → ‖complexVectorJet w
      ((G.atDepth (X.trials.sign a) (X.trials.band a).castSucc).value s.representative) ((A.test (X.member a)).input z)‖ ≤ C)
    (close : EquationsClose P J (X.trials.sign a) (X.trials.band a)
      (V.mark (A.test (X.member a)).path.freeLog (X.trials.sign a) (X.trials.band a))
      ((G.atDepth (X.trials.sign a) (X.trials.band a).castSucc).graphInput s.representative ((A.test (X.member a)).input z))) :
    SheetRead symbols A₀ clean t N c₀ (max 1 C) (size (X.member a) (X.trials.sign a) (X.trials.band a) z)
      (K * defectSize ((A.test (X.member a)).geometry.determination (X.trials.sign a) (X.trials.band a)) (X.trials.band a) p z)
      (X.trials.sign a) (X.trials.band a).castSucc (mark (A.test (X.member a)).path.freeLog (X.trials.sign a) (X.trials.band a))
      ((A.test (X.member a)).input z) := by
  have same := X.same_logarithms erased at' seed logs germ s input
  refine ⟨s, rules.solves symbols A₀ s, ?_, fun l sl w hw => sheet_input_jets s jets l sl w hw, fun a' ν ha here hν => ?_⟩
  · choose e _ using rules.equation s
    rw [← erased] at close
    refine regular.at_point symbols A₀ e close fun r l => ?_
    have h := placed₀ a z at' ready same (.equation r) 0 (equations r) trivial ⟨zero_reached _ _ _, (nonnegExponents m).zero_mem⟩
    rw [input, old, ← erased] at h
    have h := (h.reading.2 [] le_rfl).2 (unknownCoordinate n k l)
    rw [prefixOf_zero] at h
    exact h.trans small
  · have h := placed a z at' ready same a' ν ha here hν
    rw [input] at h
    rw [erased]
    exact h

/-- Above the real ray the sheets are read, beyond one level. The defects of the equations are known, at any sizes.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,223–241,839–869,905–977`. -/
theorem exists_read (X : SheetService G V mark branch J ρ O A (N + 1)) (rules : GraphRules G)
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j) (rooms : A.InAngularRooms) (order : m + 3 ≤ c.taylorOrder)
    {t t₀ : Finset (OldItem m q)} {H : RateThreshold m} {size size₀ : ι → Bool → Fin m → ℂ → ℝ} {K K₀ p p₀ c₀ η : ℝ} (K0 : 0 < K₀)
    (p0 : 0 < p₀) (η0 : 0 < η) (placed : X.Placed symbols A₀ clean t N H size K p) (placed₀ : X.Placed symbols A₀ clean t₀ 0 H size₀ K₀ p₀)
    (equations : ∀ r, OldItem.raw (.equation r) 0 ∈ t₀) (regular : RegularBelow S J c₀ η) :
    ∃ L, ∀ (K' : PacketCore G.Lift F n b) (seed : ∀ i, PacketFlagEvaluation K' (A.test i)),
      (∀ sign j l, K'.logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l)) →
      ∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).belowSide → 0 < signedHeight sign z →
        X.far.Ready (A.test i).path z.re → H.Ready (A.test i).path z.re → Far (A.test i).path L z.re →
        (∀ l, SameGermAt (K'.logarithm sign j l) ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z)) →
        SheetRead symbols A₀ clean t N c₀ (max 1 X.size) (size i sign j z)
          (K * defectSize ((A.test i).geometry.determination sign j) j p z) sign j.castSucc (mark (A.test i).path.freeLog sign j)
          ((A.test i).input z) := by
  obtain ⟨L, small⟩ := exists_defects_small A rooms order p0 (div_pos η0 K0)
  refine ⟨L, fun K' seed logs i sign j z below height ready ready' far germ => ?_⟩
  obtain ⟨s, jets, close, a, rfl, rfl, rfl, rfl, input⟩ := X.sheet i sign j z below height ready
  refine X.read_at rules erased placed placed₀ equations regular (Or.inl rfl) (seed _) logs germ ready' ?_ s
    ((X.serving.input_point a).trans input) jets close
  refine (mul_le_mul_of_nonneg_left (small _ _ _ _ below.1 far) K0.le).trans_eq ?_
  field_simp

end SheetService

end Service

#print axioms exists_regularBelow
#print axioms SheetService.same_logarithms
#print axioms SheetService.placed_of_paid
#print axioms SheetService.exists_read

end Hilbert16.CleanRoom.Series
