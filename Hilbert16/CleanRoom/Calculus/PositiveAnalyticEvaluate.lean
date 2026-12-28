import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.Blueprint.FlagCalculus.AmbientSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorSources
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.PacketCalculus.Pending.SourceCoverageDomain
import Hilbert16.Retest.PrefixSupport
/-! # The evaluation of the analytic output on a test

On one test the output is evaluated from the evaluations of the frame and of the members along the same independent
input. Its raw labels are evaluated where the output has a representative at the determination of the frame and the
evaluations of the members cover the members' labels which they read (`PositiveAnalytic.evaluation`); its backgrounds, logarithms and background raws are those of the frame and its
cutoffs those of the frame and of every member. A raw label of the output is covered at a point where the members
cover its zero prefix and the letters of its finite Taylor fiber at that determination and the zero-prefix tuple of
the members lies in the domain of the operation (`PositiveAnalytic.rawCoverage_of_members`). The labels which the
members must cover for a request are those of `PositiveAnalytic.sourceRequest`.
Source: `04-calculus.tex:90–127,223–241,245–285,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.AnalyticOperations Hilbert16.PacketCalculus
open scoped Topology BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ### The members' labels which a label of the output reads

The members' prefixes, labels and uses which a label or a use of the output reads are defined with the output core
(`PositiveAnalytic.sourcePrefixes`, `PositiveAnalytic.sourceLabels`, `PositiveAnalytic.sourceDomainUses`). -/

/-- The request of the members for one request of the output: its labels and uses together with the members' labels
and uses which they read. Source: `04-calculus.tex:95–127,245–285`. -/
def sourceRequest (A : PacketTuple C s) (R : PacketRequest m n k b) : PacketRequest m n k b := by
  classical
  exact { R with
    labels := R.labels ∪ sourceLabels A R
    domainUses := R.domainUses ++ sourceDomainUses A R.domainUses }

theorem sourceRequest_refines (A : PacketTuple C s) (R : PacketRequest m n k b) :
    R.Refines (sourceRequest A R) := by
  classical
  exact ⟨Finset.subset_union_left, subset_rfl, subset_rfl, fun _ h => List.mem_append_left _ h, le_rfl,
    fun _ => le_rfl, fun _ h => h, subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩

/-! ### Coverage of the output from the members -/

/-- At one point and determination the members cover the zero prefix and every letter of the Taylor fiber of a label
of the output, and their zero-prefix tuple lies in the domain of the operation. -/
structure MembersCover (H : RegularOperation A B) (sign : Bool) (α : PacketLabel m) (lift : Tag)
    (x : ComplexSpace (n + k)) where
  zero : ∀ i, RepresentativeAt ((A.core i).raw sign ⟨α.1, 0⟩) lift x
  letter : ∀ (p : CompletedPrefixTaylorIndex A sign α.1 α.2) (q : Fin p.1.val.length),
    RepresentativeAt ((A.core (p.2.val q)).raw sign ⟨α.1, exponentCoordinates α.1.val (p.1.val.get q)⟩) lift x
  admitted : (fun i => (zero i).value) ∈ H.domain

/-- Where the members cover a label of the output, the output has a representative there.
Source: `04-calculus.tex:95–109,245–285,623–652`. -/
theorem rawCoverage_of_members (H : RegularOperation A B) {sign : Bool} {α : PacketLabel m} {lift : Tag}
    {x : ComplexSpace (n + k)} (cover : MembersCover H sign α lift x) :
    Nonempty (RepresentativeAt (raw H sign α) lift x) :=
  ⟨Hilbert16.AnalyticOperations.OrdinaryData.completedRawTaylorSourceAt H sign α.1 α.2 lift x cover.zero cover.letter cover.admitted⟩

/-- The members cover a label of the output where their evaluations cover its members' labels at the determination
and their zero-prefix values lie in the domain of the operation. -/
def membersCover_of_evaluations (H : RegularOperation A B) {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : ∀ i, PacketEvaluation (A.core i) T) {sign : Bool} {α : PacketLabel m}
    {lift : Tag} {z : ℂ}
    (inside : ∀ i, ∀ β ∈ sourcePrefixes A sign α.1 α.2, z ∈ (E i).domain sign ⟨α.1, β⟩)
    (lifts : ∀ i β, ((E i).raw sign ⟨α.1, β⟩).lift = lift)
    (admitted : (fun i => ((E i).raw sign ⟨α.1, 0⟩).jet [] z) ∈ H.domain) :
    MembersCover H sign α lift (T.input z) := by
  classical
  let sample (i : Fin s) (β : Space α.1.val) (hβ : β ∈ sourcePrefixes A sign α.1 α.2) :
      RepresentativeAt ((A.core i).raw sign ⟨α.1, β⟩) lift (T.input z) :=
    let r := (((E i).raw sign ⟨α.1, β⟩).sample_representative (inside i β hβ)).choose
    ⟨r.representative, r.contains, r.same_lift.trans (lifts i β)⟩
  have sample_value (i : Fin s) (hβ : (0 : Space α.1.val) ∈ sourcePrefixes A sign α.1 α.2) :
      (sample i 0 hβ).value = ((E i).raw sign ⟨α.1, 0⟩).jet [] z :=
    ((((E i).raw sign ⟨α.1, 0⟩).sample_representative (inside i 0 hβ)).choose_spec []).symm
  refine ⟨fun i => sample i 0 (zero_mem_sourcePrefixes A sign α.1 α.2),
    fun p q => sample (p.2.val q) _ (letter_mem_sourcePrefixes A sign α.1 α.2 p q), ?_⟩
  convert admitted using 1
  funext i
  exact sample_value i (zero_mem_sourcePrefixes A sign α.1 α.2)

/-! ### The evaluation -/

/-- The determination of the output's raws at a depth: the band lift of the frame, and its terminal lift at the last
depth. -/
def depthLift {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) :
    Fin (m + 1) → Tag :=
  Fin.lastCases (E.terminalLift sign) (fun j => E.lift sign j)

theorem depthLift_castSucc {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) : depthLift E sign j.castSucc = E.lift sign j :=
  Fin.lastCases_castSucc _

theorem depthLift_last {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (sign : Bool) : depthLift E sign (Fin.last m) = E.terminalLift sign :=
  Fin.lastCases_last

variable (H : RegularOperation A B) (room : Room A H.domain)

/-- The points of a test where a raw label of the output has a representative at a determination. -/
def coveredDomain {R : PacketRequest m n k b} (T : PacketTest F n b R) (lift : Tag) (sign : Bool)
    (α : PacketLabel m) : Set ℂ :=
  {z | z ∈ T.ordinary.domain ∩ T.path.domain ∧ Nonempty (RepresentativeAt (raw H sign α) lift (T.input z))}

theorem coveredDomain_open {R : PacketRequest m n k b} (T : PacketTest F n b R) (lift : Tag) (sign : Bool)
    (α : PacketLabel m) : IsOpen (coveredDomain H T lift sign α) :=
  sourceCoverageDomain_open (raw H sign α) _ (T.ordinary.domain_open.inter T.path.domain_open) T.input
    T.input_continuousOn lift

/-- The points where every member evaluation covers the members' labels which a label of the output reads: the zero
prefix and every letter of its finite Taylor fiber. -/
def membersDomain {R : PacketRequest m n k b} {T : PacketTest F n b R} (members : ∀ i, PacketEvaluation (A.core i) T)
    (sign : Bool) (α : PacketLabel m) : Set ℂ :=
  {z | ∀ i, ∀ β ∈ sourcePrefixes A sign α.1 α.2, z ∈ (members i).domain sign ⟨α.1, β⟩}

theorem membersDomain_open {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (members : ∀ i, PacketEvaluation (A.core i) T) (sign : Bool) (α : PacketLabel m) :
    IsOpen (membersDomain members sign α) := by
  have h : membersDomain members sign α =
      ⋂ i, ⋂ β ∈ sourcePrefixes A sign α.1 α.2, (members i).domain sign ⟨α.1, β⟩ := by
    ext z
    simp only [membersDomain, Set.mem_setOf_eq, Set.mem_iInter]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_biInter_finset fun β _ => (members i).domain_open sign _

/-- The points of a test where a raw label of the output is evaluated: it has a representative at the determination of
the frame, and the member evaluations cover the labels which it reads. -/
def outputDomain {R : PacketRequest m n k b} (T : PacketTest F n b R) (E : PacketEvaluation C T)
    (members : ∀ i, PacketEvaluation (A.core i) T) (sign : Bool) (α : PacketLabel m) : Set ℂ :=
  coveredDomain H T (depthLift E sign α.1) sign α ∩ membersDomain members sign α

theorem outputDomain_open {R : PacketRequest m n k b} (T : PacketTest F n b R) (E : PacketEvaluation C T)
    (members : ∀ i, PacketEvaluation (A.core i) T) (sign : Bool) (α : PacketLabel m) :
    IsOpen (outputDomain H T E members sign α) :=
  (coveredDomain_open H T _ sign α).inter (membersDomain_open members sign α)

/-- On a window in which every requested occurrence of a raw label of the output is covered, the output is evaluated
on the test from the frame and the members: its raw labels at the determinations of the frame, on the covered points
where the members' evaluations cover the labels which they read,
its backgrounds, logarithms and background raws as the frame, its cutoffs as the frame and the members.
Source: `04-calculus.tex:90–127,141–158,223–241,623–652`. -/
def evaluation {R : PacketRequest m n k b} (T : PacketTest F n b R) (E : PacketEvaluation C T)
    (members : ∀ i, PacketEvaluation (A.core i) T) (window : RateThreshold m)
    (ready : ∀ᶠ u in atTop, window.Ready T.path u)
    (covers : ∀ sign α z, T.InWindow window z.re → T.MainDemandAt R sign α z →
      z ∈ outputDomain H T E members sign α) :
    PacketEvaluation (core H room) T where
  domain sign α := outputDomain H T E members sign α
  domain_open sign α := outputDomain_open H T E members sign α
  raw sign α := (raw H sign α).evaluationOfPointCoverage _ (outputDomain_open H T E members sign α) T.input
    (T.input_continuousOn.mono fun _ hz => hz.1.1) (depthLift E sign α.1) fun _ hz => hz.1.2
  coverageThreshold := ⟨window.comparisons ++ E.coverageThreshold.comparisons⟩
  coverage_ready := by
    filter_upwards [ready, E.coverage_ready] with u h₁ h₂
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact h₁ e he
    · exact h₂ e he
  requested_band sign j α hl z hz :=
    covers sign ⟨j.castSucc, α⟩ z ⟨hz.2.1, fun e he => hz.2.2 e (List.mem_append_left _ he)⟩
      (Or.inl ⟨j, α, rfl, hl, hz.1⟩)
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift sign j _ := depthLift_castSucc E sign j
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw := E.backgroundRaw
  backgroundRaw_lift := E.backgroundRaw_lift
  terminalLift := E.terminalLift
  raw_terminal_lift sign _ := depthLift_last E sign
  backgroundRaw_terminal_lift := E.backgroundRaw_terminal_lift
  background_zero_prefix := E.background_zero_prefix
  background_zero_value := E.background_zero_value
  requested_domains := by
    intro u hu owned
    have frame := E.requested_domains u hu owned
    cases hb : u.backgroundNode with
    | none =>
      dsimp only
      intro z hz
      exact covers u.sign u.label z ⟨hz.2.1, fun e he => hz.2.2 e (List.mem_append_left _ he)⟩
        (Or.inr ⟨u, hu, hb, rfl, rfl, owned, hz.1⟩)
    | some l =>
      simp only [hb] at frame ⊢
      intro z hz
      exact frame ⟨hz.1, hz.2.1, fun e he => hz.2.2 e (List.mem_append_right _ he)⟩
  cutoffDomain := Sum.elim E.cutoffDomain (fun c => (members c.1).cutoffDomain c.2)
  cutoff := Sum.rec (fun c => E.cutoff c) (fun c => (members c.1).cutoff c.2)

theorem evaluation_lift {R : PacketRequest m n k b} (T : PacketTest F n b R) (E : PacketEvaluation C T)
    (members : ∀ i, PacketEvaluation (A.core i) T) (window : RateThreshold m)
    (ready : ∀ᶠ u in atTop, window.Ready T.path u)
    (covers : ∀ sign α z, T.InWindow window z.re → T.MainDemandAt R sign α z →
      z ∈ outputDomain H T E members sign α) :
    (evaluation H room T E members window ready covers).lift = E.lift := rfl

/-- The raw jets of the output at a covered point are the jets of the composite at the members' representatives.
Source: `04-calculus.tex:95–127,245–285`. -/
theorem evaluation_jet {R : PacketRequest m n k b} (T : PacketTest F n b R) (E : PacketEvaluation C T)
    (members : ∀ i, PacketEvaluation (A.core i) T) (window : RateThreshold m)
    (ready : ∀ᶠ u in atTop, window.Ready T.path u)
    (covers : ∀ sign α z, T.InWindow window z.re → T.MainDemandAt R sign α z →
      z ∈ outputDomain H T E members sign α)
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (hz : z ∈ outputDomain H T E members sign α)
    (r : RepresentativeAt (raw H sign α) (depthLift E sign α.1) (T.input z))
    (word : List (ComplexDerivativeSlot (n + k))) :
    ((evaluation H room T E members window ready covers).raw sign α).jet word z =
      complexIndependentJet word ((raw H sign α).value r.representative) (T.input z) :=
  LiftedFunction.evaluationOfPointCoverage_jet (raw H sign α) _ (outputDomain_open H T E members sign α) T.input
    (T.input_continuousOn.mono fun _ hz => hz.1.1) _ (fun _ hz => hz.1.2) hz r word

#print axioms sourceRequest_refines
#print axioms rawCoverage_of_members
#print axioms membersCover_of_evaluations
#print axioms evaluation

end Hilbert16.CleanRoom.PositiveAnalytic
