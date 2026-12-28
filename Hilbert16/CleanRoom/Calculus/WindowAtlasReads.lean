import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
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
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.MemberReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.NodePays
import Hilbert16.CleanRoom.Calculus.NodeServed
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetReplies
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedMemberBounds
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowFringeReads
import Hilbert16.CleanRoom.Calculus.WindowNodeServed
import Hilbert16.CleanRoom.Calculus.WindowServedBandReads
import Hilbert16.CleanRoom.Calculus.WindowSheetMarks
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.Calculus.WindowTrialSheetReads
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # What the old answer pays for one atlas on the trials through the sheets

For one old atlas, the old answer pays on the served trials the raw functions of all sources at some items, the zero prefixes of the
backgrounds, and at every band the steps of the node: the owning symbols, the labels and budgets of the node and the equations. Then
the sheets at the marks of the free paths are served over the fringes of the inner bands and of the last band.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,280–306,494–537,889–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}
  {symbols : OwningDerivativeSymbols S.context} {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool}

variable (symbols A₀ clean) in
/-- What the old answer pays for one atlas on the served trials: the raw functions of all sources at some items, the zero prefixes of
the backgrounds, with the next determinations of the trials. Source: `03-separation.tex:115–205`; `04-calculus.tex:59–71,95–127`. -/
structure WindowAtlasPaid (X : WindowSheetService G V mark branch J ρ O A (N + 1)) (t : Finset (OldItem m q)) (d : ℕ) (H : RateThreshold m)
    (κ K p M K₀ p₀ : ℝ) (next : X.Index → Bool → Fin m → Tag) : Prop where
  le : N ≤ d
  κ0 : 0 ≤ κ
  K0 : 0 < K
  p0 : 0 < p
  paid : SourcesPaid symbols A₀ clean X.serving.actual X.old t d H κ K p
  common : CommonFar X.serving.actual H
  equations : ∀ r, OldItem.raw (.equation r) 0 ∈ t
  flat : ∀ l, FlatPaid X.serving.actual X.old (S.context.backgroundAtlas l) d H M K₀ p₀
  K₀0 : 0 ≤ K₀
  p₀0 : 0 < p₀
  follows : ∀ a sign (j : Fin m) (h : j.val + 1 < m), next a sign j = X.old a sign ⟨j.val + 1, h⟩

variable (symbols A₀ clean) in
/-- The node of one band at some demands: its labels among the items, its budgets paid by its bounds, and the steps of the owning
symbols, of the node and of the equations, paid on the trials for some next determinations.
Source: `04-calculus.tex:46–77,95–127,280–306,494–537,889–996`. -/
def WindowBandPaid (X : WindowSheetService G V mark branch J ρ O A (N + 1)) (t : Finset (OldItem m q)) (d : ℕ) (H : RateThreshold m)
    (next : X.Index → Bool → Fin m → Tag) (nexts : Set (X.Index → Bool → Fin m → Tag)) (J' : ComplexSpace q ≃L[ℝ] ComplexSpace q)
    (sign : Bool) (j : Fin m) (D : Finset (Demand m n k q)) (gain c₀ δ α : ℝ) : Prop :=
  0 < δ ∧ 0 ≤ α ∧ ∃ (Z₁ Y : Finset (Source m q × FlagExponent m)) (Zs : List (Finset (Source m q × FlagExponent m) × ℝ)) (β₁ K₁ K₂ K₃ : ℝ),
    (∀ l im, (Source.symbol j l im, 0) ∈ Z₁) ∧
    PointStepsRead symbols A₀ clean X.serving.actual X.trials.point X.trialOwner X.old next sign j Z₁ β₁ d H K₁ (Set.range X.trials.input) ∧
    (∀ x ∈ Y, OldItem.raw x.1 x.2 ∈ t) ∧ NodePaid G symbols A₀ clean J' sign j Y Zs N δ α c₀ gain D ∧
    ∀ nx ∈ nexts, (∀ z ∈ Zs, PointStepsRead symbols A₀ clean X.serving.actual X.trials.point X.trialOwner X.old nx sign j z.1 z.2 d H K₂ (Set.range X.trials.input)) ∧
      PointStepsRead symbols A₀ clean X.serving.actual X.trials.point X.trialOwner X.old nx sign j (equationLabels m q) 1 d H K₃ (Set.range X.trials.input)

namespace WindowSheetService

/-- Over the far points of the fringe of an inner band the sheets at the marks of the paths are served, from what the old answer pays
for one atlas. Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,280–306,889–1004`. -/
theorem exists_inner_paid (X : WindowSheetService G V mark branch J ρ O A (N + 1)) (rules : GraphRules G)
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j) (rooms : A.InAngularRooms) (low : m + 6 ≤ c.taylorOrder)
    (low' : m + 6 ≤ O.taylorOrder) {t : Finset (OldItem m q)} {d : ℕ} {H : RateThreshold m} {κ K p M K₀ p₀ : ℝ}
    {next : X.Index → Bool → Fin m → Tag} (paid : WindowAtlasPaid symbols A₀ clean X t d H κ K p M K₀ p₀ next) {c₀ η : ℝ} (η0 : 0 < η)
    (regular : RegularBelow S J c₀ η) {δ α gain : ℝ} (weight : 24 * (κ + 1) / δ ≤ c.minimumSideWeight) (sign : Bool) (j : Fin m)
    (h : j.val + 1 < m) {D : Finset (Demand m n k q)} (band : WindowBandPaid symbols A₀ clean X t d H next {next} J sign j D gain c₀ δ α) :
    ∃ L, ∀ {C' : PacketCore G.Lift F n b} (seed : ∀ i, PacketFlagEvaluation C' (A.test i)),
      (∀ sign j l, C'.logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l)) →
      ∀ i z, z ∈ ((A.test i).geometry.room sign j).fringe → X.far.Ready (A.test i).path z.re → H.Ready (A.test i).path z.re →
        Far (A.test i).path L z.re →
        (∀ l, SameGermAt (C'.logarithm sign j l) ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z)) →
        ServedPoint symbols A₀ clean gain c₀ D sign j (mark (A.test i).path.freeLog sign j)
          (mark (A.test i).path.freeLog sign ⟨j.val + 1, h⟩) ((A.test i).input z) := by
  obtain ⟨δ0, α0, Z₁, Y, Zs, β₁, K₁, K₂, K₃, owners, roots, listed, pays, steps⟩ := band
  obtain ⟨stepsZ, zero⟩ := steps next rfl
  exact X.exists_inner_served rules erased rooms low low' paid.le paid.κ0 paid.K0 paid.p0 paid.paid paid.common paid.equations paid.flat
    η0 regular δ0 α0 weight sign j h (fun a => paid.follows a sign j h) owners roots listed stepsZ zero pays

/-- Over the far points of the fringe of the last band the sheets at the marks of the paths are served with every terminal
determination, from what the old answer pays for one atlas.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,90–127,210–241,675–687,889–1004`. -/
theorem exists_last_paid (X : WindowSheetService G V mark branch J ρ O A (N + 1)) (rules : GraphRules G)
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j) (low' : m + 6 ≤ O.taylorOrder) {t : Finset (OldItem m q)} {d : ℕ}
    {H : RateThreshold m} {κ K p M K₀ p₀ : ℝ} {next : X.Index → Bool → Fin m → Tag}
    (paid : WindowAtlasPaid symbols A₀ clean X t d H κ K p M K₀ p₀ next) {c₀ η η' : ℝ} (η0 : 0 < η) (η'0 : 0 ≤ η')
    (regular : RegularBelow S J c₀ η) (regular' : RegularBelow S (limitJacobian P) c₀ η')
    {Zc : Set (ComplexSpace (n + q))} (convex : Convex ℝ Zc) (compact : IsCompact Zc) (over : LeavesOver symbols A₀ clean (rawLabels t) Zc)
    (margin : ∀ sign (w : ComplexSpace ((n + q) + k)), ordinaryPart (n + q) k w ∈ Zc →
      (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
      ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
        ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value (ordinaryPart (n + q) k y)) w).comp
          (unknownInclusion n k q))‖ ≤ 1 / 2)
    (box : ∀ a, ordinaryPart (n + q) k (X.trials.input a) ∈ Zc) (room : ∀ t ∈ closure c.ordinary.larger, t ∈ G.ordinary.complexDomain ∧ G.ordinary.complexInput t ∈ Zc)
    (sign : Bool) (j : Fin m) (last : j.val + 1 = m) {δ α gain : ℝ} {D : Finset (Demand m n k q)}
    (band : WindowBandPaid symbols A₀ clean X t d H next (range fun T : G.Lift => fun _ _ _ => G.erase T) (limitJacobian P) sign j D gain c₀ δ α) :
    ∃ L, ∀ {C' : PacketCore G.Lift F n b} (seed : ∀ i, PacketFlagEvaluation C' (A.test i)),
      (∀ sign j l, C'.logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l)) →
      ∀ i z, z ∈ ((A.test i).geometry.room sign j).fringe → X.far.Ready (A.test i).path z.re → H.Ready (A.test i).path z.re →
        Far (A.test i).path L z.re →
        (∀ l, SameGermAt (C'.logarithm sign j l) ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z)) →
        ∀ T : G.Lift, ServedPoint symbols A₀ clean gain c₀ D sign j (mark (A.test i).path.freeLog sign j) T ((A.test i).input z) := by
  obtain ⟨δ0, α0, Z₁, Y, Zs, β₁, K₁, K₂, K₃, owners, roots, listed, pays, steps⟩ := band
  exact X.exists_last_served rules erased low' paid.le paid.K0 paid.p0 paid.paid paid.common paid.equations paid.flat η0 η'0 regular
    regular' δ0 convex compact over margin box room sign j last owners roots listed (fun T => (steps _ ⟨T, rfl⟩).1)
    (fun T => (steps _ ⟨T, rfl⟩).2) pays

/-- Bounds at the places of the trials with some derivatives hold with fewer. -/
theorem Placed.mono_jets (X : WindowSheetService G V mark branch J ρ O A N) {t : Finset (OldItem m q)} {d d' : ℕ} {H : RateThreshold m}
    {size : ι → Bool → Fin m → ℂ → ℝ} {K p : ℝ} (h : X.Placed symbols A₀ clean t d H size K p) (le : d' ≤ d) :
    X.Placed symbols A₀ clean t d' H size K p := fun a z at' ready same a' ν ha here hν =>
  (h a z at' ready same a' ν ha here hν).mono le le_rfl le_rfl

/-- The sheets over all far points at or below the sides are read at the marks of the paths, from what the old answer pays for one
atlas. Source: `03-separation.tex:91–205,276–277`; `04-calculus.tex:46–77,90–127,223–241,675–687,905–977`. -/
theorem exists_bands_paid (X : WindowSheetService G V mark branch J ρ O A (N + 1)) (rules : GraphRules G)
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j) (rooms : A.InAngularRooms) (order : m + 3 ≤ c.taylorOrder)
    {t : Finset (OldItem m q)} {d : ℕ} {H : RateThreshold m} {κ K p M K₀ p₀ : ℝ} {next : X.Index → Bool → Fin m → Tag}
    (paid : WindowAtlasPaid (contextSymbols S) A₀ clean X t d H κ K p M K₀ p₀ next) (main : OldItem.raw .main 0 ∈ t) {c₀ η : ℝ} (η0 : 0 < η)
    (regular : RegularBelow S J c₀ η) (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → mark φ sign j = mark φ sign' j) :
    ∃ L, ∀ (K' : PacketCore G.Lift F n b) (seed : ∀ i, PacketFlagEvaluation K' (A.test i)),
      (∀ sign j l, K'.logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l)) →
      (∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain → X.far.Ready (A.test i).path z.re →
        H.Ready (A.test i).path z.re → Far (A.test i).path L z.re →
        ∀ l, SameGermAt (K'.logarithm sign j l) ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z)) →
      (∀ i sign (j : Fin m), j.val = 0 → ∀ z ∈ ((A.test i).geometry.room sign j).domain,
        H.Ready (A.test i).path z.re → RootReadAt A₀ (A.test i) (mark (A.test i).path.freeLog) sign j z) →
      BandsRead A₀ clean A (fun i => mark (A.test i).path.freeLog) t N ⟨X.far.comparisons ++ (H.comparisons ++ (farThreshold m L).comparisons)⟩
        c₀ (max 1 X.size) (bandSize A κ) (fun i sign j z => K * defectSize ((A.test i).geometry.determination sign j) j p z) := by
  have placed := WindowSheetService.placed_of_paid X (symbols := contextSymbols S) (A₀ := A₀) (clean := clean) paid.κ0 paid.paid paid.common
  exact X.exists_bands_read rules erased rooms order paid.K0 paid.p0 η0 (Placed.mono_jets X placed paid.le)
    (Placed.mono_jets X placed (Nat.zero_le _)) (fun i sign sign' j z e _ => congrArg (fun x => Real.exp (κ * x + κ)) e) paid.equations main regular firstMarks

/-- The zero prefix of an atlas is read with a bounded size at the marks of the paths, from the zero prefixes which the old answer pays.
Source: `04-calculus.tex:59–72,90–127,905–977`. -/
theorem exists_bounded_paid (X : WindowSheetService G V mark branch J ρ O A (N + 1)) (rules : GraphRules G)
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j) (rooms : A.InAngularRooms) (order : m + 3 ≤ c.taylorOrder)
    {t : Finset (OldItem m q)} {d : ℕ} {H : RateThreshold m} {κ K p M K₀ p₀ M' K' p' : ℝ} {next : X.Index → Bool → Fin m → Tag}
    (paid : WindowAtlasPaid (contextSymbols S) A₀ clean X t d H κ K p M K₀ p₀ next) (flat : FlatPaid X.serving.actual X.old A₀ d H M' K' p')
    {c₀ η : ℝ} (η0 : 0 < η) (regular : RegularBelow S J c₀ η)
    (firstMarks : ∀ φ sign sign' (j : Fin m), j.val = 0 → mark φ sign j = mark φ sign' j) :
    ∃ L, ∀ (K'' : PacketCore G.Lift F n b) (seed : ∀ i, PacketFlagEvaluation K'' (A.test i)),
      (∀ sign j l, K''.logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l)) →
      (∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain → X.far.Ready (A.test i).path z.re →
        H.Ready (A.test i).path z.re → Far (A.test i).path L z.re →
        ∀ l, SameGermAt (K''.logarithm sign j l) ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z)) →
      (∀ i sign (j : Fin m), j.val = 0 → ∀ z ∈ ((A.test i).geometry.room sign j).domain,
        H.Ready (A.test i).path z.re → RootReadAt A₀ (A.test i) (mark (A.test i).path.freeLog) sign j z) →
      BandsRead A₀ clean A (fun i => mark (A.test i).path.freeLog) {.raw .main 0} N
        ⟨X.far.comparisons ++ (H.comparisons ++ (farThreshold m L).comparisons)⟩
        c₀ (max 1 X.size) (fun _ _ _ _ => M') (fun i sign j z => K' * defectSize ((A.test i).geometry.determination sign j) j p' z) := by
  have placed := WindowSheetService.placed_of_paid X (symbols := contextSymbols S) (A₀ := A₀) (clean := clean) paid.κ0 paid.paid paid.common
  have bounded := X.placed_of_flat (symbols := contextSymbols S) (clean := clean) flat paid.common
  exact X.exists_bands_read rules erased rooms order paid.K0 paid.p0 η0 (Placed.mono_jets X bounded paid.le)
    (Placed.mono_jets X placed (Nat.zero_le _)) (fun _ _ _ _ _ _ _ => rfl) paid.equations (Finset.mem_singleton_self _) regular
    firstMarks

/-- Over the far points of the fringe of one band, beyond a level, two adjacent sheets at the marks of the paths serve some demands of a
member and of all its backgrounds, for every evaluation whose logarithms have there the germs of the marks.
Source: `04-calculus.tex:46–77,95–109,943–1004`. -/
def WindowBandServed (X : WindowSheetService G V mark branch J ρ O A (N + 1)) (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool)
    (H : RateThreshold m) (gain c₀ : ℝ) (D : Finset (Demand m n k q)) (sign : Bool) (j : Fin m) (L : ℝ) : Prop :=
  ∀ {C' : PacketCore G.Lift F n b} (seed : ∀ i, PacketFlagEvaluation C' (A.test i)),
    (∀ sign j l, C'.logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l)) →
    ∀ (last : ι → Bool → G.Lift) i z, z ∈ ((A.test i).geometry.room sign j).fringe →
      (⟨X.far.comparisons ++ (H.comparisons ++ (farThreshold m L).comparisons)⟩ : RateThreshold m).Ready (A.test i).path z.re →
      (∀ l, SameGermAt (C'.logarithm sign j l) ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z)) →
      ServedPoint (contextSymbols S) C.toPacketAtlas clean gain c₀ D sign j (mark (A.test i).path.freeLog sign j)
        (nextMark (mark (A.test i).path.freeLog) (last i) sign j) ((A.test i).input z) ∧
      ∀ l, ServedPoint (contextSymbols S) (C.backgroundAtlas l) true gain c₀ D sign j (mark (A.test i).path.freeLog sign j)
        (nextMark (mark (A.test i).path.freeLog) (last i) sign j) ((A.test i).input z)

/-- Over the far points of the fringe of one band two adjacent sheets at the marks of the paths serve the demands of a member and of all
its backgrounds, from what the old answer pays for these atlases.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,90–127,210–241,889–1004`. -/
theorem exists_band_served (X : WindowSheetService G V mark branch J ρ O A (N + 1)) (rules : GraphRules G)
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j) (rooms : A.InAngularRooms) (low : m + 6 ≤ c.taylorOrder)
    (low' : m + 6 ≤ O.taylorOrder) (C : PacketCore Tag F (n + q) (Fin.append b u)) (clean : Bool) {t : Finset (OldItem m q)} {d : ℕ}
    {H : RateThreshold m} {κ K p M K₀ p₀ : ℝ} {next : X.Index → Bool → Fin m → Tag}
    (paid : ∀ s, WindowAtlasPaid (contextSymbols S) (SheetService.memberAtlas C s) (SheetService.memberClean clean s) X t d H κ K p M K₀ p₀ next)
    {c₀ η η' : ℝ} (η0 : 0 < η) (η'0 : 0 ≤ η') (regular : RegularBelow S J c₀ η) (regular' : RegularBelow S (limitJacobian P) c₀ η')
    {Zc : Set (ComplexSpace (n + q))} (convex : Convex ℝ Zc) (compact : IsCompact Zc)
    (over : ∀ s, LeavesOver (contextSymbols S) (SheetService.memberAtlas C s) (SheetService.memberClean clean s) (rawLabels t) Zc)
    (margin : ∀ sign (w : ComplexSpace ((n + q) + k)), ordinaryPart (n + q) k w ∈ Zc →
      (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
      ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
        ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value (ordinaryPart (n + q) k y)) w).comp
          (unknownInclusion n k q))‖ ≤ 1 / 2)
    (box : ∀ a, ordinaryPart (n + q) k (X.trials.input a) ∈ Zc) (room : ∀ t ∈ closure c.ordinary.larger, t ∈ G.ordinary.complexDomain ∧ G.ordinary.complexInput t ∈ Zc)
    (sign : Bool) (j : Fin m) {gain : ℝ} {D : Finset (Demand m n k q)}
    (inner : j.val + 1 < m → ∀ s, ∃ δ α, 24 * (κ + 1) / δ ≤ c.minimumSideWeight ∧
      WindowBandPaid (contextSymbols S) (SheetService.memberAtlas C s) (SheetService.memberClean clean s) X t d H next {next} J sign j D gain c₀ δ α)
    (final : j.val + 1 = m → ∀ s, ∃ δ α, WindowBandPaid (contextSymbols S) (SheetService.memberAtlas C s) (SheetService.memberClean clean s) X t d H next
      (range fun T : G.Lift => fun _ _ _ => G.erase T) (limitJacobian P) sign j D gain c₀ δ α) :
    ∃ L, X.WindowBandServed C clean H gain c₀ D sign j L := by
  classical
  haveI : Fintype (Option (Fin m)) := inferInstance
  by_cases h : j.val + 1 < m
  · choose δ α weight band using inner h
    choose L served using fun s => X.exists_inner_paid rules erased rooms low low' (paid s) η0 regular (weight s) sign j h (band s)
    let L' : ℝ := ∑ s, |L s|
    have le (s : Option (Fin m)) : L s ≤ L' :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun s => |L s|) (fun s _ => abs_nonneg _) (Finset.mem_univ s))
    refine ⟨L', fun {C'} seed logs last i z hz ready germ => ?_⟩
    obtain ⟨readyX, rest⟩ := (RateThreshold.ready_append X.far _).mp ready
    obtain ⟨readyH, readyL⟩ := (RateThreshold.ready_append H (farThreshold m L')).mp rest
    have far := farThreshold_ready readyL
    have next : nextMark (mark (A.test i).path.freeLog) (last i) sign j = mark (A.test i).path.freeLog sign ⟨j.val + 1, h⟩ := by
      simp only [nextMark, dif_pos h]
    rw [next]
    exact ⟨served none seed logs i z hz readyX readyH (far.mono (le none)) germ,
      fun l => served (some l) seed logs i z hz readyX readyH (far.mono (le (some l))) germ⟩
  · have lastBand : j.val + 1 = m := by omega
    choose δ α band using final lastBand
    choose L served using fun s => X.exists_last_paid rules erased low' (paid s) η0 η'0 regular regular' convex compact (over s) margin
      box room sign j lastBand (band s)
    let L' : ℝ := ∑ s, |L s|
    have le (s : Option (Fin m)) : L s ≤ L' :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun s => |L s|) (fun s _ => abs_nonneg _) (Finset.mem_univ s))
    refine ⟨L', fun {C'} seed logs last i z hz ready germ => ?_⟩
    obtain ⟨readyX, rest⟩ := (RateThreshold.ready_append X.far _).mp ready
    obtain ⟨readyH, readyL⟩ := (RateThreshold.ready_append H (farThreshold m L')).mp rest
    have far := farThreshold_ready readyL
    exact ⟨served none seed logs i z hz readyX readyH (far.mono (le none)) germ _,
      fun l => served (some l) seed logs i z hz readyX readyH (far.mono (le (some l))) germ _⟩

end WindowSheetService

#print axioms WindowSheetService.exists_inner_paid
#print axioms WindowSheetService.exists_last_paid
#print axioms WindowSheetService.exists_band_served
#print axioms WindowSheetService.exists_bands_paid
#print axioms WindowSheetService.exists_bounded_paid

end Hilbert16.CleanRoom.Series
