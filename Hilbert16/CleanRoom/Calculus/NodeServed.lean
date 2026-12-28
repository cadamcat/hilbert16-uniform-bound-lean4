import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.Calculus.FringeReads
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.MemberReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.NodePays
import Hilbert16.CleanRoom.Calculus.OldDemands
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TerminalReads
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Served points over the fringes

The bounds of the two adjacent sheets over a far point of a fringe pay the demands of their node. So the old trials which serve the
sheets give served points over the fringes of all bands, the last one included.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,280–306,494–537,889–1004`. -/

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
  {symbols : OwningDerivativeSymbols S.context} {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool} {sign : Bool}
  {j : Fin m}

theorem NodeReads.mono {g : GraphNode G sign j} {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {Y : Finset (Source m q × FlagExponent m)}
    {N : ℕ} {δ a c K K' : ℝ} (h : NodeReads symbols A₀ clean g J Y N δ a c K) (le : K ≤ K') : NodeReads symbols A₀ clean g J Y N δ a c K' :=
  ⟨h.solves, fun w hw => (h.inner w hw).trans le, fun w hw => (h.outer w hw).trans le,
    fun w hw => (h.rate w hw).trans (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le),
    fun x hx at' hν t ht => (h.raws x hx at' hν t ht).mono le_rfl (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le), h.inner_regular, h.outer_regular, h.margin⟩

theorem NodeTransitions.mono {g : GraphNode G sign j} {Z : Finset (Source m q × FlagExponent m)} {β : ℝ} {N : ℕ} {K K' : ℝ}
    (h : NodeTransitions symbols A₀ clean g Z β N K) (le : K ≤ K') : NodeTransitions symbols A₀ clean g Z β N K' := fun x hx at' hν => by
  obtain ⟨T, between, smooth, bound⟩ := h x hx at' hν
  exact ⟨T, between, smooth, fun w hw => (bound w hw).trans (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le)⟩

variable {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}

variable (G symbols A₀ clean) in
/-- The demands of a node at some labels and budgets are paid far out by its bounds with one constant. The old transitions are read
at finitely many sets of labels, each with its own budget.
Source: `04-calculus.tex:46–77,95–127,280–306,889–996`. -/
def NodePaid (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) (sign : Bool) (j : Fin m) (Y : Finset (Source m q × FlagExponent m))
    (Zs : List (Finset (Source m q × FlagExponent m) × ℝ)) (N : ℕ) (δ a c gain : ℝ) (D : Finset (Demand m n k q)) : Prop :=
  ∀ K : ℝ, ∃ far : ℝ, ∀ g : GraphNode G sign j, far ≤ (g.toNode symbols A₀).scale →
    NodeReads symbols A₀ clean g J Y N δ a c K → (∀ z ∈ Zs, NodeTransitions symbols A₀ clean g z.1 z.2 N K) →
    NodeTransitions symbols A₀ clean g (equationLabels m q) 1 N K → ∀ d ∈ D, (g.toNode symbols A₀).Meets clean gain c d

namespace SheetService

/-- Over the far points of the fringe of an inner band the sheets at the marks of the paths are served.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,280–306,889–1004`. -/
theorem exists_inner_served (X : SheetService G V mark branch J ρ O A (N + 1)) (rules : GraphRules G)
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j) (rooms : A.InAngularRooms) (low : m + 6 ≤ c.taylorOrder)
    (low' : m + 6 ≤ O.taylorOrder) {t : Finset (OldItem m q)} {d : ℕ} (le : N ≤ d) {H : RateThreshold m} {κ K p : ℝ} (κ0 : 0 ≤ κ)
    (K0 : 0 < K) (p0 : 0 < p) (paid : SourcesPaid symbols A₀ clean X.serving.actual X.old t d H κ K p) (common : CommonFar X.serving.actual H)
    (equations : ∀ r, OldItem.raw (.equation r) 0 ∈ t) {M K₀ p₀ : ℝ}
    (flat : ∀ l, FlatPaid X.serving.actual X.old (S.context.backgroundAtlas l) d H M K₀ p₀) {c₀ η : ℝ} (η0 : 0 < η)
    (regular : RegularBelow S J c₀ η) {δ α : ℝ} (δ0 : 0 < δ) (α0 : 0 ≤ α) (weight : 24 * (κ + 1) / δ ≤ c.minimumSideWeight)
    (sign : Bool) (j : Fin m) (h : j.val + 1 < m) {next : X.Index → Bool → Fin m → Tag}
    (follows : ∀ a, next a sign j = X.old a sign ⟨j.val + 1, h⟩) {Z₁ : Finset (Source m q × FlagExponent m)} {β₁ K₁ : ℝ}
    (owners : ∀ l im, (Source.symbol j l im, 0) ∈ Z₁) (roots : StepsRead symbols A₀ clean X.serving.actual X.old next sign j Z₁ β₁ d H K₁ (Set.range X.trials.input))
    {Y : Finset (Source m q × FlagExponent m)} {Zs : List (Finset (Source m q × FlagExponent m) × ℝ)} {K₂ K₃ gain : ℝ} {D : Finset (Demand m n k q)}
    (listed : ∀ x ∈ Y, OldItem.raw x.1 x.2 ∈ t)
    (steps : ∀ z ∈ Zs, StepsRead symbols A₀ clean X.serving.actual X.old next sign j z.1 z.2 d H K₂ (Set.range X.trials.input))
    (zero : StepsRead symbols A₀ clean X.serving.actual X.old next sign j (equationLabels m q) 1 d H K₃ (Set.range X.trials.input))
    (pays : NodePaid G symbols A₀ clean J sign j Y Zs N δ α c₀ gain D) :
    ∃ L, ∀ {C' : PacketCore G.Lift F n b} (seed : ∀ i, PacketFlagEvaluation C' (A.test i)),
      (∀ sign j l, C'.logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l)) →
      ∀ i z, z ∈ ((A.test i).geometry.room sign j).fringe → X.far.Ready (A.test i).path z.re → H.Ready (A.test i).path z.re →
        Far (A.test i).path L z.re →
        (∀ l, SameGermAt (C'.logarithm sign j l) ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z)) →
        ServedPoint symbols A₀ clean gain c₀ D sign j (mark (A.test i).path.freeLog sign j)
          (mark (A.test i).path.freeLog sign ⟨j.val + 1, h⟩) ((A.test i).input z) := by
  obtain ⟨L₁, K', reads⟩ := X.exists_fringe_reads rules erased rooms low low' le κ0 K0 p0 paid common equations flat η0 regular δ0 α0
    weight sign j h follows owners roots
  obtain ⟨far, hfar⟩ := pays (max K' (max K₂ K₃))
  obtain ⟨L₂, scales⟩ := exists_scales_small A one_pos far
  refine ⟨max L₁ L₂, fun {C'} seed logs i z hz ready₁ ready₂ level germ => ?_⟩
  obtain ⟨g, point, lift, next', scale, nodeReads, trans⟩ := reads seed logs i z hz ready₁ ready₂ (level.mono (le_max_left _ _)) germ
  have distance : far ≤ (g.toNode symbols A₀).scale := by
    rw [scale]
    exact (scales i sign j z (BandRoom.fringe_subset_belowSide _ hz) (level.mono (le_max_right _ _))).1
  have nr := nodeReads Y listed
  exact ⟨g, point, lift, next', nr.solves, hfar g distance (nr.mono (le_max_left _ _))
    (fun z hz => (trans z.1 z.2 K₂ (steps z hz)).mono ((le_max_left _ _).trans (le_max_right _ _)))
    ((trans _ 1 K₃ zero).mono ((le_max_right _ _).trans (le_max_right _ _)))⟩

/-- Over the far points of the fringe of the last band the sheets at the marks of the paths are served, with the terminal sheet at
every determination. Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,90–127,210–241,675–687,889–1004`. -/
theorem exists_last_served_at_trials (X : SheetService G V mark branch J ρ O A (N + 1)) (rules : GraphRules G)
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j) (low' : m + 6 ≤ O.taylorOrder) {t : Finset (OldItem m q)} {d : ℕ}
    (le : N ≤ d) {H : RateThreshold m} {κ K p : ℝ} (K0 : 0 < K) (p0 : 0 < p)
    (paid : SourcesPaid symbols A₀ clean X.serving.actual X.old t d H κ K p) (common : CommonFar X.serving.actual H)
    (equations : ∀ r, OldItem.raw (.equation r) 0 ∈ t) {M K₀ p₀ : ℝ}
    (flat : ∀ l, FlatPaid X.serving.actual X.old (S.context.backgroundAtlas l) d H M K₀ p₀) {c₀ η η' : ℝ} (η0 : 0 < η) (η'0 : 0 ≤ η')
    (regular : RegularBelow S J c₀ η) (regular' : RegularBelow S (limitJacobian P) c₀ η') {δ α : ℝ} (δ0 : 0 < δ)
    {Zc : Set (ComplexSpace (n + q))} (convex : Convex ℝ Zc) (compact : IsCompact Zc) (over : LeavesOver symbols A₀ clean (rawLabels t) Zc)
    (margin : ∀ sign (w : ComplexSpace ((n + q) + k)), ordinaryPart (n + q) k w ∈ Zc →
      (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
      ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
        ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value (ordinaryPart (n + q) k y)) w).comp
          (unknownInclusion n k q))‖ ≤ 1 / 2)
    (box : ∀ a, ordinaryPart (n + q) k (X.trials.input a) ∈ Zc)
    (room : ∀ t ∈ closure c.ordinary.larger, t ∈ G.ordinary.complexDomain ∧ G.ordinary.complexInput t ∈ Zc)
    (sign : Bool) (j : Fin m) (last : j.val + 1 = m) {next : X.Index → Bool → Fin m → Tag} {Z₁ : Finset (Source m q × FlagExponent m)}
    {β₁ K₁ : ℝ} (owners : ∀ l im, (Source.symbol j l im, 0) ∈ Z₁)
    (roots : StepsRead symbols A₀ clean X.serving.actual X.old next sign j Z₁ β₁ d H K₁ (Set.range X.trials.input))
    {Y : Finset (Source m q × FlagExponent m)} {Zs : List (Finset (Source m q × FlagExponent m) × ℝ)} {K₂ K₃ gain : ℝ} {D : Finset (Demand m n k q)}
    (listed : ∀ x ∈ Y, OldItem.raw x.1 x.2 ∈ t)
    (steps : ∀ T : G.Lift, ∀ z ∈ Zs, StepsRead symbols A₀ clean X.serving.actual X.old (fun _ _ _ => G.erase T) sign j z.1 z.2 d H K₂
      (Set.range X.trials.input))
    (zero : ∀ T : G.Lift, StepsRead symbols A₀ clean X.serving.actual X.old (fun _ _ _ => G.erase T) sign j (equationLabels m q) 1 d H K₃ (Set.range X.trials.input))
    (pays : NodePaid G symbols A₀ clean (limitJacobian P) sign j Y Zs N δ α c₀ gain D) :
    ∃ L, ∀ {C' : PacketCore G.Lift F n b} (seed : ∀ i, PacketFlagEvaluation C' (A.test i)),
      (∀ sign j l, C'.logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l)) →
      ∀ i z, z ∈ ((A.test i).geometry.room sign j).fringe → X.far.Ready (A.test i).path z.re → H.Ready (A.test i).path z.re →
        Far (A.test i).path L z.re → (∀ l, SameGermAt (C'.logarithm sign j l) ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z)) → ∀ T : G.Lift,
        ServedPoint symbols A₀ clean gain c₀ D sign j (mark (A.test i).path.freeLog sign j) T ((A.test i).input z) := by
  obtain ⟨L₁, K', reads⟩ := X.exists_terminal_reads rules erased low' (α := α) le K0 p0 paid common equations flat η0 η'0 regular regular'
    δ0 convex compact over margin box room sign j last owners roots
  obtain ⟨far, hfar⟩ := pays (max K' (max K₂ K₃))
  obtain ⟨L₂, scales⟩ := exists_scales_small A one_pos far
  refine ⟨max L₁ L₂, fun {C'} seed logs i z hz ready₁ ready₂ level germ T => ?_⟩
  obtain ⟨g, point, lift, next', scale, nodeReads, trans⟩ := reads seed logs i z hz ready₁ ready₂ (level.mono (le_max_left _ _)) germ T
  have distance : far ≤ (g.toNode symbols A₀).scale := by
    rw [scale]
    exact (scales i sign j z (BandRoom.fringe_subset_belowSide _ hz) (level.mono (le_max_right _ _))).1
  have nr := nodeReads Y listed
  exact ⟨g, point, lift, next', nr.solves, hfar g distance (nr.mono (le_max_left _ _))
    (fun z hz => (trans z.1 z.2 K₂ (steps T z hz)).mono ((le_max_left _ _).trans (le_max_right _ _)))
    ((trans _ 1 K₃ (zero T)).mono ((le_max_right _ _).trans (le_max_right _ _)))⟩

/-- Over the far points of the fringe of the last band the sheets at the marks of the paths are served, with the terminal sheet at
every determination. Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,90–127,210–241,675–687,889–1004`. -/
theorem exists_last_served (X : SheetService G V mark branch J ρ O A (N + 1)) (rules : GraphRules G)
    (erased : ∀ φ sign j, G.erase (mark φ sign j) = V.mark φ sign j) (low' : m + 6 ≤ O.taylorOrder) {t : Finset (OldItem m q)} {d : ℕ}
    (le : N ≤ d) {H : RateThreshold m} {κ K p : ℝ} (K0 : 0 < K) (p0 : 0 < p)
    (paid : SourcesPaid symbols A₀ clean X.serving.actual X.old t d H κ K p) (common : CommonFar X.serving.actual H)
    (equations : ∀ r, OldItem.raw (.equation r) 0 ∈ t) {M K₀ p₀ : ℝ}
    (flat : ∀ l, FlatPaid X.serving.actual X.old (S.context.backgroundAtlas l) d H M K₀ p₀) {c₀ η η' : ℝ} (η0 : 0 < η) (η'0 : 0 ≤ η')
    (regular : RegularBelow S J c₀ η) (regular' : RegularBelow S (limitJacobian P) c₀ η') {δ α : ℝ} (δ0 : 0 < δ)
    {Zc : Set (ComplexSpace (n + q))} (convex : Convex ℝ Zc) (compact : IsCompact Zc) (over : LeavesOver symbols A₀ clean (rawLabels t) Zc)
    (margin : ∀ sign (w : ComplexSpace ((n + q) + k)), ordinaryPart (n + q) k w ∈ Zc →
      (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
      ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
        ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value (ordinaryPart (n + q) k y)) w).comp
          (unknownInclusion n k q))‖ ≤ 1 / 2)
    (box : X.trials.box ⊆ Zc) (room : ∀ t ∈ closure c.ordinary.larger, t ∈ G.ordinary.complexDomain ∧ G.ordinary.complexInput t ∈ Zc)
    (sign : Bool) (j : Fin m) (last : j.val + 1 = m) {next : X.Index → Bool → Fin m → Tag} {Z₁ : Finset (Source m q × FlagExponent m)}
    {β₁ K₁ : ℝ} (owners : ∀ l im, (Source.symbol j l im, 0) ∈ Z₁)
    (roots : StepsRead symbols A₀ clean X.serving.actual X.old next sign j Z₁ β₁ d H K₁ (Set.range X.trials.input))
    {Y : Finset (Source m q × FlagExponent m)} {Zs : List (Finset (Source m q × FlagExponent m) × ℝ)} {K₂ K₃ gain : ℝ} {D : Finset (Demand m n k q)}
    (listed : ∀ x ∈ Y, OldItem.raw x.1 x.2 ∈ t)
    (steps : ∀ T : G.Lift, ∀ z ∈ Zs, StepsRead symbols A₀ clean X.serving.actual X.old (fun _ _ _ => G.erase T) sign j z.1 z.2 d H K₂
      (Set.range X.trials.input))
    (zero : ∀ T : G.Lift, StepsRead symbols A₀ clean X.serving.actual X.old (fun _ _ _ => G.erase T) sign j (equationLabels m q) 1 d H K₃ (Set.range X.trials.input))
    (pays : NodePaid G symbols A₀ clean (limitJacobian P) sign j Y Zs N δ α c₀ gain D) :
    ∃ L, ∀ {C' : PacketCore G.Lift F n b} (seed : ∀ i, PacketFlagEvaluation C' (A.test i)),
      (∀ sign j l, C'.logarithm sign j l = (G.atDepth sign j.castSucc).pullback G.erase (S.context.logarithm sign j l)) →
      ∀ i z, z ∈ ((A.test i).geometry.room sign j).fringe → X.far.Ready (A.test i).path z.re → H.Ready (A.test i).path z.re →
        Far (A.test i).path L z.re → (∀ l, SameGermAt (C'.logarithm sign j l) ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z)) → ∀ T : G.Lift,
        ServedPoint symbols A₀ clean gain c₀ D sign j (mark (A.test i).path.freeLog sign j) T ((A.test i).input z) :=
  X.exists_last_served_at_trials rules erased low' le K0 p0 paid common equations flat η0 η'0 regular regular'
    δ0 convex compact over margin (fun a => box (X.trial_in_box a)) room sign j last owners roots listed steps zero pays

end SheetService

#print axioms SheetService.exists_inner_served
#print axioms SheetService.exists_last_served_at_trials
#print axioms SheetService.exists_last_served

end Hilbert16.CleanRoom.Series
