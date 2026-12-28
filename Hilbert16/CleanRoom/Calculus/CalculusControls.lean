import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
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
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChronologyDatumSwap
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.GraphDatumSwap
import Hilbert16.CleanRoom.Calculus.GraphSampleGerms
import Hilbert16.CleanRoom.Calculus.HistoryDatumSwap
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PulledBackRawsContract
import Hilbert16.CleanRoom.Calculus.RetentionDatumSwap
import Hilbert16.CleanRoom.Calculus.RetestDatumControl
import Hilbert16.CleanRoom.Calculus.RetestDeterminations
import Hilbert16.CleanRoom.Calculus.RetestStartingExpression
import Hilbert16.CleanRoom.Calculus.SelectedOldAngularEstimates
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.RequestRooms.AngularRooms
/-!
# Controls for the calculus contracts

Named negatives, positives and replacements of installed root data for the four
calculus statements.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

section Targets

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

/-- The constant comparison `0` is not a rate or gap expression. -/
theorem RateGapExpression.not_constant (c : ℝ) : ¬ RateGapExpression (.constant c : RateExpression m) := by
  rintro (⟨j, h⟩ | ⟨j, h⟩ | ⟨i, j, _, h⟩ | ⟨i, j, _, h⟩) <;> cases h

/-- The anchor clock is not a rate or gap expression. -/
theorem RateGapExpression.not_sinceAnchor : ¬ RateGapExpression (.sinceAnchor : RateExpression m) := by
  rintro (⟨j, h⟩ | ⟨j, h⟩ | ⟨i, j, _, h⟩ | ⟨i, j, _, h⟩) <;> cases h

/-- Named negative: a threshold that reads the time since the anchor is never a common
far threshold. Source: `04-calculus.tex:59–72`. -/
theorem CommonFar.not_of_clock {far : RateThreshold m} {e : RateExpression m} {c : ℝ}
    (he : (e, c) ∈ far.comparisons) (clock : ¬ e.ClockFree) : ¬ CommonFar A far :=
  fun h => clock (h _ he).clockFree

/-- Named negative: the delay `(.sinceAnchor, D)` is never a common far threshold. -/
theorem CommonFar.not_sinceAnchor (D : ℝ) : ¬ CommonFar A ⟨[(.sinceAnchor, D)]⟩ :=
  fun h => RateGapExpression.not_sinceAnchor (h _ (List.mem_singleton_self _))

/-- Named negative: the constant comparison is never a common far threshold. -/
theorem CommonFar.not_constant (c D : ℝ) : ¬ CommonFar A ⟨[(.constant c, D)]⟩ :=
  fun h => RateGapExpression.not_constant c (h _ (List.mem_singleton_self _))

/-- Named negative: a plan listing the constant comparison `0` is not a rate and gap plan.
Source: `04-calculus.tex:52–55,66–72`. -/
theorem PlanRateGap.not_constant {plan : QuantitativePacketPlan R}
    (h : (.constant 0 : RateExpression m) ∈ plan.comparisons) : ¬ PlanRateGap plan :=
  fun rate => RateGapExpression.not_constant 0 (rate _ h)

/-- Named negative: a datum one of whose plans lists the constant comparison `0` has no
uniform full forward data; the constant plan, which would admit no family, is rejected.
Source: `04-calculus.tex:46–77`. -/
theorem FullForwardData.not_of_constant_plan {C : PacketCore Tag F n b} {D : PacketData C}
    (R' : PacketRequest m n k b) (h : (.constant 0 : RateExpression m) ∈ (D.plan R').comparisons) :
    ¬ FullForwardData D :=
  fun full => PlanRateGap.not_constant h (full.1 R')

/-- Positive: thresholds in the band logarithms, with any numbers, form a common far
threshold of every family. -/
theorem CommonFar.of_logarithms (c : Fin m → ℝ) :
    CommonFar A ⟨(List.finRange m).map fun j => (.logarithm j, c j)⟩ := by
  intro e he
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
  exact Or.inl ⟨j, rfl⟩

/-- Positive: a delay after the anchor added to the family's threshold is not read by the
targets: the rate and gap readiness is unchanged.
Source: `04-calculus.tex:52–55,66–72`. -/
theorem RateReady.cons_clock {H : RateThreshold m} {P : FreePath F} {u D : ℝ} :
    RateReady ⟨(.sinceAnchor, D) :: H.comparisons⟩ P u ↔ RateReady H P u := by
  constructor
  · intro h e he rate
    exact h e (List.mem_cons_of_mem _ he) rate
  · intro h e he rate
    rcases List.mem_cons.mp he with rfl | he
    · exact absurd rate RateGapExpression.not_sinceAnchor
    · exact h e he rate

/-- Positive: the prescribed backstep of a member is a forward target once the family's
rate and gap inequalities hold there, with the empty common threshold. -/
theorem ForwardTarget.at_backstep {i : ι}
    (ready : RateReady A.threshold (A.test i).path ((A.test i).workingAnchor - R.backstep)) :
    ForwardTarget A ⟨[]⟩ i (((A.test i).workingAnchor - R.backstep : ℝ) : ℂ) := by
  refine ⟨by simp, by simpa using ready, fun e he => by simp at he⟩

/-- Positive: along every member's real ray the forward targets of any common far
threshold exist from some time on. -/
theorem ForwardTarget.eventually_real {far : RateThreshold m} (h : CommonFar A far) (i : ι) :
    ∀ᶠ u : ℝ in atTop, ForwardTarget A far i (u : ℂ) := by
  have own : ∀ᶠ u in atTop, A.threshold.Ready (A.test i).path u := by
    have each : ∀ e ∈ {e | e ∈ A.threshold.comparisons},
        ∀ᶠ u in atTop, e.2 ≤ e.1.eval (A.test i).path u :=
      fun e he => (A.comparisons_diverge i e he).eventually_ge_atTop e.2
    exact (Filter.eventually_all_finite A.threshold.comparisons.finite_toSet).mpr each
  filter_upwards [own, h.eventually_ready i,
    eventually_ge_atTop ((A.test i).workingAnchor - R.backstep)] with u ready common late
  exact ⟨by simpa using late, by simpa using RateThreshold.Ready.rateReady ready, by simpa using common⟩

/-- A ready column strictly past the cut cannot be missed by starting a narrowed room later.
Source: `04-calculus.tex:46–53,66–72,110–122`. -/
theorem ResponseAtTargets.not_of_gap {C : PacketCore Tag F n b}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {O : FlagPacketResponse A seed}
    {far : RateThreshold m} {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (target : ForwardTarget A far i z) (past : (A.test i).workingAnchor - R.backstep < z.re)
    (gap : z.re ≤ ((O.family.test i).geometry.room sign j).start) :
    ¬ ResponseAtTargets O far :=
  fun h => (not_lt_of_ge gap) ((h i z target).1 past sign j)

/-- The selected bounds cannot use a delay to skip a numerically ready forward target.
Source: `04-calculus.tex:59–72`. -/
theorem ResponseAtTargets.not_of_bounds_delay {C : PacketCore Tag F n b}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {O : FlagPacketResponse A seed}
    {far : RateThreshold m} {i : ι} {z : ℂ} (target : ForwardTarget A far i z)
    (late : ¬ O.bounds.threshold.Ready (O.family.test i).path z.re) : ¬ ResponseAtTargets O far :=
  fun h => late (h i z target).2

/-- A loss tolerance must have a bound with common numerical comparisons.
Source: `04-calculus.tex:59–72,115–122`. -/
theorem ResponseSourceLosses.not_of_unabsorbed {C : PacketCore Tag F n b}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {O : FlagPacketResponse A seed}
    {ε : ℝ} (positive : 0 < ε)
    (unabsorbed : ∀ (K : ℝ) (H : RateThreshold m), 0 ≤ K → CommonFar O.family H →
      ¬ NumericalSourceLossBounds O.family O.evaluation O.bounds.toUniformPacketBounds
        O.bounds.fixedSourceLossData ε K ⟨O.bounds.threshold.comparisons ++ H.comparisons⟩) :
    ¬ ResponseSourceLosses O := by
  intro losses
  obtain ⟨K, H, hk, common, bound⟩ := losses ε positive
  exact unabsorbed K H hk common bound

end Targets

section Composition

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom system} {branch : RealOrdinaryBranch room.problem}

/-- Named negative: the pulled-back raw must itself be represented. If at a usable forward
target of a band a label of that band paid by the request has no pulled-back representative
at the member's mark, the composition clause fails. Source: `04-calculus.tex:1068–1076`. -/
theorem CompositionServed.not_of_absent (graph : LiftedImplicitGraph system room branch)
    {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
    {far : RateThreshold m} {marks : ι → Bool → Fin m → graph.Lift}
    {terminal : ι → Bool → graph.Lift}
    {tails : AmbientCoefficientTails system} {basis : OldImplicitTailBasis system}
    {library : OldImplicitTailLibrary system tails basis}
    {first : {j : library.Index // library.start j = 0}} {Z : PacketCore graph.Lift F n b}
    {i : ι} {sign : Bool} {z : ℂ} {label : PacketLabel m}
    (height : 0 ≤ signedHeight sign z)
    (target : ChartTarget system.context.freeDomain A far i z) (reads : MainRawTarget (A.test i) sign label z)
    (absent : IsEmpty (RepresentativeAt (Z.raw sign label)
      (depthMark (marks i sign) (terminal i sign) label.1) ((A.test i).input z))) :
    ¬ CompositionServed graph A far marks terminal library first Z := by
  intro h
  obtain ⟨_, new, _⟩ := h i sign label z reads height target
  exact absent.false new

/-- Named negative: a terminal label paid at a usable target by a use with an earlier owner
must be composed there with the member's terminal sheet. If the pulled-back raw has no
representative at the terminal mark, the composition clause fails.
Source: `04-calculus.tex:95–109,1077–1080`. -/
theorem CompositionServed.not_of_absent_terminal (graph : LiftedImplicitGraph system room branch)
    {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
    {far : RateThreshold m} {marks : ι → Bool → Fin m → graph.Lift}
    {terminal : ι → Bool → graph.Lift}
    {tails : AmbientCoefficientTails system} {basis : OldImplicitTailBasis system}
    {library : OldImplicitTailLibrary system tails basis}
    {first : {j : library.Index // library.start j = 0}} {Z : PacketCore graph.Lift F n b}
    {i : ι} {sign : Bool} {z : ℂ} {label : PacketLabel m}
    (last : label.1 = Fin.last m) (height : 0 ≤ signedHeight sign z)
    (target : ChartTarget system.context.freeDomain A far i z) (reads : MainRawTarget (A.test i) sign label z)
    (absent : IsEmpty (RepresentativeAt (Z.raw sign label) (terminal i sign)
      ((A.test i).input z))) :
    ¬ CompositionServed graph A far marks terminal library first Z := by
  intro h
  obtain ⟨_, new, _⟩ := h i sign label z reads height target
  have mark : depthMark (marks i sign) (terminal i sign) label.1 = terminal i sign := by
    rw [last]; exact Fin.lastCases_last
  exact absent.false (mark ▸ new)

/-- Positive: a terminal domain use with any owner pays its label on the owner's region.
Source: `04-calculus.tex:95–109,128–134`. -/
theorem Refinement.Paid.of_terminal_use {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {u : PacketDomainUse m} (hu : u ∈ W.domainUses) (main : u.backgroundNode = none)
    (last : u.label.1 = Fin.last m) {z : ℂ} (inside : z ∈ Refinement.region T u) :
    Refinement.Paid T u.sign u.label z :=
  Or.inr ⟨u, hu, main, rfl, rfl, Or.inr (Or.inr (by rw [last]; rfl)), inside⟩

/-- Named negative: a request is served only on boxes inside the real domain of every old
operand along the limiting branch. A box with a real point whose limiting root leaves an
operand's real chart (a pole of the operand) does not fit. Source: `04-calculus.tex:46–50`. -/
theorem OperandBoxFits.not_of_pole (graph : LiftedImplicitGraph system room branch)
    {W : PacketRequest m n k b} {Lift : Type} {O : PacketCore Lift F (n + q) (Fin.append b u)}
    {x : Space n} (inside : (fun l => (x l : ℂ)) ∈ closure W.ordinary.larger)
    (pole : graph.ordinary.realInput x ∉ O.ordinaryDomain) :
    ¬ OperandBoxFits graph W O :=
  fun h => pole (h x inside)

/-- Named negative: the box of a request lies in each of its ordinary domain requirements.
Source: `04-calculus.tex:46–50`; `03-separation.tex:91–98`. -/
theorem RoomFits.not_of_requirement {Lift : Type} {C : PacketCore Lift F n b}
    {W : PacketRequest m n k b} {cut : RequestTruncations C W} {U : Set (ComplexSpace n)}
    (hU : U ∈ W.ordinaryDomainRequirements) (outside : ¬ closure W.ordinary.larger ⊆ U) :
    ¬ RoomFits C W cut :=
  fun h => outside (fun _ hz => (h hz).1 U hU)

/-- Positive: a truncation fixed with a request may omit an actual child above its cutoff.
For budget `1`, children `0` and `3/2`, and cutoff `5/4`, the truncation retains only `0`, and
the retained child lies below `max 0 1 + 1`. Source: `03-separation.tex:132–147`. -/
theorem PrefixTruncation.omits_above_cutoff {m n : ℕ} {b : Space n} {T : PacketTree m n b}
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (support : ∀ a : ℝ, a ∈ T.children sign j α ↔ a = 0 ∨ a = 3 / 2) :
    ∃ cut : PrefixTruncation T sign j α 1, cut.terms = {0} ∧ (3 / 2 : ℝ) ∉ cut.terms ∧
      ∀ a ∈ cut.terms, a < max 0 (1 : ℝ) + 1 := by
  refine ⟨⟨5 / 4, by norm_num, {0}, ?_⟩, rfl, by norm_num, ?_⟩
  · intro a
    rw [support, Finset.mem_singleton]
    constructor
    · rintro rfl; norm_num
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · norm_num at h
  · intro a ha
    rw [Finset.mem_singleton] at ha
    subst ha; norm_num

/-- Named negative: the transition series is paid on the same samples as the serving. At a
fringe chart target where the band sheet of the member's mark is absent, the transition
clause of a requested transition fails. Source: `04-calculus.tex:1006–1009,1049–1076`. -/
theorem TransitionServed.not_of_absent_sheet (graph : LiftedImplicitGraph system room branch)
    {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
    {far : RateThreshold m} {marks : ι → Bool → Fin m → graph.Lift}
    {terminal : ι → Bool → graph.Lift}
    {tails : AmbientCoefficientTails system} {basis : OldImplicitTailBasis system}
    {library : OldImplicitTailLibrary system tails basis}
    {first : {j : library.Index // library.start j = 0}} {Z : PacketCore graph.Lift F n b}
    {cut : RequestTruncations Z W} {C : ℝ} {t : TransitionRequest m} (ht : t ∈ W.transitions)
    {i : ι} {z : ℂ} (fringe : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (target : ChartTarget system.context.freeDomain A far i z)
    (absent : IsEmpty (VectorRepresentativeAt (graph.atDepth t.sign t.band.castSucc)
      (marks i t.sign t.band) ((A.test i).input z))) :
    ¬ TransitionServed graph A far marks terminal library first Z cut C := by
  intro h
  obtain ⟨sheet, _⟩ := h t ht i z fringe target
  exact absent.false sheet

/-- Named negative: the truncated transition remainder is bounded with every requested
derivative. If at one fringe chart target, for every choice of the representatives (the old
logarithm read at any old tag), some requested derivative of the composed remainder exceeds
the precision, the transition clause fails. Source: `04-calculus.tex:1049–1076`. -/
theorem TransitionServed.not_of_large (graph : LiftedImplicitGraph system room branch)
    {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
    {far : RateThreshold m} {marks : ι → Bool → Fin m → graph.Lift}
    {terminal : ι → Bool → graph.Lift}
    {tails : AmbientCoefficientTails system} {basis : OldImplicitTailBasis system}
    {library : OldImplicitTailLibrary system tails basis}
    {first : {j : library.Index // library.start j = 0}} {Z : PacketCore graph.Lift F n b}
    {cut : RequestTruncations Z W} {C : ℝ} {t : TransitionRequest m} (ht : t ∈ W.transitions)
    {i : ι} {z : ℂ} (fringe : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (target : ChartTarget system.context.freeDomain A far i z) {word : List (ComplexDerivativeSlot (n + k))}
    (hword : word ∈ W.derivatives)
    (large : ∀ (sheet : VectorRepresentativeAt (graph.atDepth t.sign t.band.castSucc)
        (marks i t.sign t.band) ((A.test i).input z))
      (inner : RepresentativeAt (Z.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩)
        (marks i t.sign t.band) ((A.test i).input z))
      (child : ∀ a : (cut t ht).terms, RepresentativeAt
        (Z.raw t.sign (PacketLabel.child t.band t.prefixValues a))
        (depthMark (marks i t.sign) (terminal i t.sign) t.band.succ) ((A.test i).input z))
      (old : Tag) (logarithm : RepresentativeAt (system.context.logarithm t.sign t.band t.band)
        old (ordinaryGraphInput ((A.test i).input z) sheet.value)),
      C * Real.exp (-t.budget * (Complex.exp logarithm.value).re) <
        ‖complexIndependentJet word (fun y =>
            (Z.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).value inner.representative y -
              ∑ a : (cut t ht).terms,
                Complex.exp (-(a.1 : ℂ) * Complex.exp
                  ((system.context.logarithm t.sign t.band t.band).value logarithm.representative
                    (ordinaryGraphInput y
                      ((graph.atDepth t.sign t.band.castSucc).value sheet.representative y)))) *
                (Z.raw t.sign (PacketLabel.child t.band t.prefixValues a)).value
                  (child a).representative y)
            ((A.test i).input z)‖) :
    ¬ TransitionServed graph A far marks terminal library first Z cut C := by
  intro h
  obtain ⟨sheet, _, inner, child, old, _, logarithm, _, _, _, _, _, _, bound⟩ :=
    h t ht i z fringe target
  exact absurd (bound word hword) (not_le.mpr (large sheet inner child old logarithm))

/-- Named negative: a graph whose real room misses the real point of a chart target serves
no family with that target. Source: `04-calculus.tex:675–687`. -/
theorem ComparisonFamilyServed.not_of_real_gap (graph : LiftedImplicitGraph system room branch)
    {broadOrder N r : ℕ} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    {far : RateThreshold m} {marks : ι → Bool → Fin m → graph.Lift}
    {terminal : ι → Bool → graph.Lift} {broadRadius C c : ℝ}
    {small : ℝ → VanishingModulus} {i : ι} {t : ℝ} (sign : Bool)
    (target : ChartTarget system.context.freeDomain A far i t)
    (gap : packetRealSourcePath (A.test i) t ∉ graph.realDomain) :
    ¬ ComparisonFamilyServed graph broadOrder N r A far marks terminal broadRadius C c small :=
  fun h => gap (h.1 i sign t target).1

/-- Named negative: the first-band mark is the real one. A serving whose first-band mark
differs from the graph's real lift at a real chart target is not a serving.
Source: `04-calculus.tex:675–687,847–849`. -/
theorem ComparisonFamilyServed.not_of_first_mark (graph : LiftedImplicitGraph system room branch)
    {broadOrder N r : ℕ} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    {far : RateThreshold m} {marks : ι → Bool → Fin m → graph.Lift}
    {terminal : ι → Bool → graph.Lift} {broadRadius C c : ℝ}
    {small : ℝ → VanishingModulus} {i : ι} {t : ℝ} (sign : Bool)
    (target : ChartTarget system.context.freeDomain A far i t)
    (other : marks i sign system.context.firstBand ≠
      graph.realLift (packetRealSourcePath (A.test i) t)) :
    ¬ ComparisonFamilyServed graph broadOrder N r A far marks terminal broadRadius C c small :=
  fun h => other (h.1 i sign t target).2.1

/-- Named negative: the old determination of a band mark is that of the old equations whose
contracted root on the broad tube it represents. A serving at a usable target where no old
equation chart read with the erased mark has its root on the tube is not a serving.
Source: `04-calculus.tex:825–913,943–947`. -/
theorem ComparisonFamilyServed.not_of_no_root (graph : LiftedImplicitGraph system room branch)
    {broadOrder N r : ℕ} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    {far : RateThreshold m} {marks : ι → Bool → Fin m → graph.Lift}
    {terminal : ι → Bool → graph.Lift} {broadRadius C c : ℝ}
    {small : ℝ → VanishingModulus} {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (band : z ∈ usablePacketBand (A.test i) sign j) (height : 0 < signedHeight sign z)
    (target : ChartTarget system.context.freeDomain A far i z)
    (none : ∀ value, ¬ TubeRootAt branch (A.test i) sign j z (graph.erase (marks i sign j)) N
      broadOrder broadRadius C value) :
    ¬ ComparisonFamilyServed graph broadOrder N r A far marks terminal broadRadius C c small := by
  intro h
  obtain ⟨_, root⟩ := h.2.1 i sign j z band height target
  exact none _ root

/-- Named negative: the terminal sheet of each member is present on the terminal owning fringe.
Source: `04-calculus.tex:923–925,1077–1080`. -/
theorem ComparisonFamilyServed.not_of_no_terminal (graph : LiftedImplicitGraph system room branch)
    {broadOrder N r : ℕ} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι}
    {far : RateThreshold m} {marks : ι → Bool → Fin m → graph.Lift}
    {terminal : ι → Bool → graph.Lift} {broadRadius C c : ℝ}
    {small : ℝ → VanishingModulus} {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (last : j.val + 1 = m) (fringe : z ∈ ((A.test i).geometry.room sign j).fringe)
    (target : ChartTarget system.context.freeDomain A far i z)
    (absent : IsEmpty (VectorRepresentativeAt (graph.atDepth sign (Fin.last m)) (terminal i sign)
      ((A.test i).input z))) :
    ¬ ComparisonFamilyServed graph broadOrder N r A far marks terminal broadRadius C c small :=
  fun h => absent.false (h.2.2.2.2.2.1 i sign j z last fringe target).some

/-- Named negative: two admitted families whose sheets differ near a common chart target,
with jet-equivalent tests, violate coherence.
Source: `04-calculus.tex:663–666,927–939`. -/
theorem ComparisonOverlap.not_of_split (graph : LiftedImplicitGraph system room branch)
    {identify : ℕ} {W W' : PacketRequest m n k b} {ι ι' : Type}
    {A : ControlledPacketTests F b W ι} {A' : ControlledPacketTests F b W' ι'}
    {far far' : RateThreshold m}
    {marks : ι → Bool → Fin m → graph.Lift} {marks' : ι' → Bool → Fin m → graph.Lift}
    {i : ι} {i' : ι'} {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ usablePacketBand (A.test i) sign j) (hz' : z ∈ usablePacketBand (A'.test i') sign j)
    (target : ChartTarget system.context.freeDomain A far i z) (target' : ChartTarget system.context.freeDomain A' far' i' z)
    (jets : TestsJetEquivalent identify (A.test i) (A'.test i') z)
    (rep : VectorRepresentativeAt (graph.atDepth sign j.castSucc) (marks i sign j)
      ((A.test i).input z))
    (rep' : VectorRepresentativeAt (graph.atDepth sign j.castSucc) (marks' i' sign j)
      ((A'.test i').input z))
    (split : ¬ ((graph.atDepth sign j.castSucc).value rep.representative
      =ᶠ[𝓝 ((A.test i).input z)] (graph.atDepth sign j.castSucc).value rep'.representative)) :
    ¬ ComparisonOverlap graph identify A A' far far' marks marks' :=
  fun h => split ((h i i' sign j z hz hz' target target' jets).2 rep rep')

/-- Named negative: the tests of the new chart take the actual real backgrounds as reference
backgrounds. A family member whose reference background differs from the old chart's real
background on the branch at a forward real time in the branch's source room is rejected.
Source: `04-calculus.tex:795–811`. -/
theorem ChartReferences.not_of_background (branch : RealOrdinaryBranch room.problem)
    {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι} {i : ι} {t : ℝ}
    (late : (A.test i).workingAnchor - W.backstep ≤ t)
    (inside : packetRealSourcePath (A.test i) t ∈ room.problem.sourceDomain)
    (off : (A.test i).path.referenceBackground t ≠
      system.context.realBackgroundFunction
        (realOrdinaryGraphInput (packetRealSourcePath (A.test i) t)
          (branch.value (packetRealSourcePath (A.test i) t)))) :
    ¬ ChartReferences branch A :=
  fun h => off (h i t late inside)

/-- Positive: the admission reads no old test, flag evaluation or later mark. A family in its
angular rooms, with the common flag control, Taylor controls and the actual real backgrounds
as reference backgrounds, running on old free paths with small tunings, slow on its forward range, explicit from its
working starts and with the consecutive floor ready after its common starts, is admitted.
Source: `02-flags.tex:389–404`; `03-separation.tex:91–112`; `04-calculus.tex:34–57,73–74,795–811`. -/
theorem AdmittedFamily.of_controls (branch : RealOrdinaryBranch room.problem)
    {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
    (angular : A.InAngularRooms)
    (cap : Blueprint.FamilyCapControl A.test)
    (taylor : OrdinaryTaylorControl A W.taylorOrder)
    (references : ChartReferences branch A) (paths : OldFreePaths (system := system) A)
    (tuned : ∀ i, TunedFreeRules (A.test i).path) (slow : SlowForward A)
    (explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep))
    (floor : FloorAfterStarts A) :
    AdmittedFamily branch A :=
  ⟨angular, cap, ⟨taylor⟩, references, paths, tuned, slow, explicit, floor⟩

/-- Negative: a member whose real free input leaves the old free room at one column of its
forward ray from the backstep is not on an old free path, and the family is not admitted.
Source: `04-calculus.tex:36–42,46–57`. -/
theorem AdmittedFamily.not_of_free_miss (branch : RealOrdinaryBranch room.problem)
    {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι} (i : ι) (t : ℝ)
    (late : (A.test i).workingAnchor - W.backstep ≤ t)
    (miss : packetFreeInput (packetRealSourcePath (A.test i) t) ∉ system.context.freeDomain) :
    ¬ AdmittedFamily branch A :=
  fun h => miss (h.2.2.2.2.1 i t late)

/-- The graph can prepare independently for each finite request with its words below a bound and its angles below the
ceiling of the accuracy, the order and the bound, and serves its admitted families on their ready working domains.
Source: `04-calculus.tex:46–77,223–231`. -/
theorem ComparisonGraphWith.serves {graph : LiftedImplicitGraph system room branch}
    {previous broadOrder identify : ℕ} (h : ComparisonGraphWith graph previous broadOrder identify) :
    ∃ marking : ComparisonMarking F b graph.Lift, ∀ accuracy r T : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ demand : PacketRequest m n k b, OrdinaryRequirementsAtGerm demand →
      (∀ word ∈ demand.derivatives, word.length ≤ T) → (∀ j, demand.maximumJoinEpsilon j ≤ ceiling j) →
      ∃ (W : PacketRequest m n k b) (N : ℕ),
      ComparisonRequestPrepared graph identify demand W accuracy N r ∧
      ∀ {ι : Type} (A : ControlledPacketTests F b W ι), AdmittedFamily branch A →
        ∃ (far : RateThreshold m) (broadRadius C c : ℝ) (small : ℝ → VanishingModulus)
          (B : GraphEvaluationFamily room.problem.sourceDomain system.context.freeDomain A far),
          CommonFar A far ∧ (∀ i, ∀ᶠ u : ℝ in atTop, ForwardTarget A far i (u : ℂ)) ∧
          ComparisonFamilyServed graph broadOrder N r B.actual far (fun i => marking.band (A.test i))
            (fun i => marking.terminal (A.test i)) broadRadius C c small := by
  obtain ⟨marking, marked⟩ := h
  refine ⟨marking, fun accuracy r T => ?_⟩
  obtain ⟨ceiling, positive, serves⟩ := marked.2.2.2.2.1 accuracy r T
  refine ⟨ceiling, positive, fun demand domains lengths below => ?_⟩
  obtain ⟨W, N, prepared, serve⟩ := serves demand domains lengths below
  refine ⟨W, N, prepared, fun A admitted => ?_⟩
  obtain ⟨far, radius, C, c, small, B, common, _, _, _, served⟩ := serve _ A admitted
  exact ⟨far, radius, C, c, small, B, common, fun i => ForwardTarget.eventually_real common i, served⟩

end Composition

section Swaps

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {origin : RootCertificate P A}
  (datum : PacketData P.core) (paths : PacketPathSupply P.core datum)

/-- The selected angular estimates do not change when the installed root data are
replaced. Source: `04-calculus.tex:46–77,494–605`. -/
theorem selectedOldAngularEstimates_replaceRootDatum
    {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
    {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
    {H : StageHistory origin Y B} :
    SelectedOldAngularEstimates (H.replaceRootDatum origin datum paths) ↔
      SelectedOldAngularEstimates H := Iff.rfl

private theorem Retention.determined_cast {I I' J : Endpoint origin} (same : I = I')
    (g : Retention I J) :
    (same ▸ g : Retention I' J).DeterminedRetestReceipt ↔ g.DeterminedRetestReceipt := by
  subst same
  rfl

/-- Changing the ambient root certificate preserves the endpoint fields
of this chronology. The selected datum stays installed on the same
refined field. Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:254–269`. -/
theorem Retention.determinedRetestReceipt_replaceRootDatum {E J : Endpoint origin}
    (r : Retention E J) :
    (r.replaceRootDatum datum paths).DeterminedRetestReceipt ↔ r.DeterminedRetestReceipt := by
  constructor
  · rintro ⟨_, _, erase, pair, paid⟩
    refine ⟨E.history.chain.has_retainedStartingExpression,
      J.history.chain.has_retainedStartingExpression, erase,
      (r.pair_replaceRootDatum datum paths erase).1 pair, ?_⟩
    exact paid
  · rintro ⟨_, _, erase, pair, paid⟩
    refine ⟨(E.replaceRootDatum datum paths).history.chain.has_retainedStartingExpression,
      (J.replaceRootDatum datum paths).history.chain.has_retainedStartingExpression, erase,
      (r.pair_replaceRootDatum datum paths erase).2 pair, ?_⟩
    exact paid

/-- Reindex the primitive receipt at the first member of the chronology
while retaining the datum on the refined endpoint field. -/
theorem Retention.determinedRetestReceipt_replaceRootDatumFirst {E J : Endpoint origin}
    (r : Retention E.first J) :
    (r.replaceRootDatumFirst datum paths).DeterminedRetestReceipt ↔ r.DeterminedRetestReceipt :=
  (Retention.determined_cast (E.first_replaceRootDatum datum paths).symm
    (r.replaceRootDatum datum paths)).trans (r.determinedRetestReceipt_replaceRootDatum datum paths)

/-- An entire determined retest, with corrected inputs retestable on the original chart,
remains valid when the data installed on its root are replaced. Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:254–269`. -/
theorem retestFiniteRecipeDetermined_replaceRootDatum {E J : Endpoint origin}
    (primitive : Retention E.first J) {sub : ℕ → ℕ}
    (original : RetestFiniteRecipeDetermined E J primitive sub)
    (retested : primitive.CorrectedInputsRetested (E := E)) :
    RetestFiniteRecipeDetermined (E.replaceRootDatum datum paths) (J.replaceRootDatum datum paths)
      (primitive.replaceRootDatumFirst datum paths) sub := by
  intro matchNew _
  exact retestFiniteRecipe_replaceRootDatum datum paths primitive (original.recipe retested) matchNew

end Swaps

#print axioms RateGapExpression.not_constant
#print axioms RateGapExpression.not_sinceAnchor
#print axioms CommonFar.not_of_clock
#print axioms CommonFar.not_sinceAnchor
#print axioms CommonFar.not_constant
#print axioms PlanRateGap.not_constant
#print axioms FullForwardData.not_of_constant_plan
#print axioms CommonFar.of_logarithms
#print axioms RateReady.cons_clock
#print axioms ForwardTarget.at_backstep
#print axioms ForwardTarget.eventually_real
#print axioms ResponseAtTargets.not_of_gap
#print axioms ResponseAtTargets.not_of_bounds_delay
#print axioms ResponseSourceLosses.not_of_unabsorbed
#print axioms CompositionServed.not_of_absent
#print axioms CompositionServed.not_of_absent_terminal
#print axioms Refinement.Paid.of_terminal_use
#print axioms OperandBoxFits.not_of_pole
#print axioms RoomFits.not_of_requirement
#print axioms PrefixTruncation.omits_above_cutoff
#print axioms TransitionServed.not_of_absent_sheet
#print axioms TransitionServed.not_of_large
#print axioms ComparisonFamilyServed.not_of_real_gap
#print axioms ComparisonFamilyServed.not_of_first_mark
#print axioms ComparisonFamilyServed.not_of_no_root
#print axioms ComparisonFamilyServed.not_of_no_terminal
#print axioms ComparisonOverlap.not_of_split
#print axioms ChartReferences.not_of_background
#print axioms AdmittedFamily.of_controls
#print axioms AdmittedFamily.not_of_free_miss
#print axioms ComparisonGraphWith.serves
#print axioms selectedOldAngularEstimates_replaceRootDatum
#print axioms Retention.determinedRetestReceipt_replaceRootDatum
#print axioms Retention.determinedRetestReceipt_replaceRootDatumFirst
#print axioms retestFiniteRecipeDetermined_replaceRootDatum

end Hilbert16.CleanRoom
