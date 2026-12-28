import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListJoint
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
/-! # Evaluations at other terminal marks

The terminal raw functions of a packet are ordinary coefficients, read at any mark: every representative has one at
any tag with the same room and value. So an evaluation can be read at other terminal marks with the same jets and
rooms (`PositiveAnalytic.PacketEvaluation.retagTerminal`); its estimates, which read only jets and rooms, are
estimates of the evaluation at the new marks (`PositiveAnalytic.retagBounds`), and joint estimates of a frame and
members are joint estimates with the members at the frame's terminal marks (`PositiveAnalytic.retagJoint`).
Source: `03-separation.tex:106–109`; `04-calculus.tex:90–109,141–158,245–313`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A lifted evaluation read at the tag `t` when `p` holds, where its function then has a representative at `t` with the
room and the value of each representative. The jets are unchanged. -/
def LiftedEvaluation.retagIf {d : ℕ} {g : LiftedFunction Tag d} {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (V : LiftedEvaluation g D input) (p : Prop) [Decidable p] (t : Tag)
    (free : p → ∀ r : g.Representative, ∃ r' : g.Representative, g.tag r' = t ∧ g.domain r' = g.domain r ∧
      g.value r' = g.value r) : LiftedEvaluation g D input where
  lift := if p then t else V.lift
  jet := V.jet
  locally_represented z hz := by
    obtain ⟨W, r, hW, hzW, tag, rep⟩ := V.locally_represented z hz
    by_cases hp : p
    · obtain ⟨r', tag', domain, value⟩ := free hp r
      refine ⟨W, r', hW, hzW, by rw [if_pos hp]; exact tag', fun w hw => ?_⟩
      rw [domain, value]
      exact rep w hw
    · exact ⟨W, r, hW, hzW, by rw [if_neg hp]; exact tag, rep⟩

/-- A terminal raw function of an atlas whose terminal raws keep their marks has a representative at every tag with
the room and the value of a given one. -/
theorem leaf_free {K : PacketAtlas Tag F n b} (free : TerminalMarksFree K) (sign : Bool) {α : PacketLabel m}
    (leaf : α.1 = Fin.last m) (t : Tag) (r : (K.raw sign α).Representative) :
    ∃ r' : (K.raw sign α).Representative, (K.raw sign α).tag r' = t ∧
      (K.raw sign α).domain r' = (K.raw sign α).domain r ∧ (K.raw sign α).value r' = (K.raw sign α).value r := by
  obtain ⟨j, ν⟩ := α
  subst leaf
  exact free sign ν r t

variable {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- **An evaluation at other terminal marks**: the terminal raws and terminal background raws are read at the marks
`t`, with the same jets and rooms. -/
def PacketEvaluation.retagTerminal (E : PacketEvaluation C T) (t : Bool → Tag)
    (marks : TerminalMarksFree C.toPacketAtlas) (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l)) :
    PacketEvaluation C T :=
  { E with
    raw := fun sign α => LiftedEvaluation.retagIf (E.raw sign α) (α.1 = Fin.last m) (t sign)
      (fun leaf => leaf_free marks sign leaf (t sign))
    raw_lift := fun sign j α => by
      dsimp only [LiftedEvaluation.retagIf]
      rw [if_neg (Fin.castSucc_lt_last j).ne]
      exact E.raw_lift sign j α
    backgroundRaw := fun l sign α => LiftedEvaluation.retagIf (E.backgroundRaw l sign α) (α.1 = Fin.last m) (t sign)
      (fun leaf => leaf_free (backgrounds l) sign leaf (t sign))
    backgroundRaw_lift := fun l sign j α => by
      dsimp only [LiftedEvaluation.retagIf]
      rw [if_neg (Fin.castSucc_lt_last j).ne]
      exact E.backgroundRaw_lift l sign j α
    terminalLift := t
    raw_terminal_lift := fun sign ν => by
      dsimp only [LiftedEvaluation.retagIf]
      exact if_pos rfl
    backgroundRaw_terminal_lift := fun l sign ν => by
      dsimp only [LiftedEvaluation.retagIf]
      exact if_pos rfl }

section Transport

variable (t : Bool → Tag) (marks : TerminalMarksFree C.toPacketAtlas)
  (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l))

/-- At other terminal marks every atom has the same jets. -/
theorem retag_atom_jet (E : PacketEvaluation C T) (a : PacketAtom C) :
    (a.evaluation (PacketEvaluation.retagTerminal E t marks backgrounds)).jet = (a.evaluation E).jet := by
  cases a <;> rfl

/-- At other terminal marks a representative of an atom at its old mark has one at its new mark with the same room and
value. -/
theorem retag_atom (E : PacketEvaluation C T) (a : PacketAtom C) (r : a.function.Representative)
    (hr : a.function.tag r = (a.evaluation E).lift) :
    ∃ r' : a.function.Representative,
      a.function.tag r' = (a.evaluation (PacketEvaluation.retagTerminal E t marks backgrounds)).lift ∧
        a.function.domain r' = a.function.domain r ∧ a.function.value r' = a.function.value r := by
  cases a with
  | raw sign α =>
    by_cases leaf : α.1 = Fin.last m
    · obtain ⟨r', tag, domain, value⟩ := leaf_free marks sign leaf (t sign) r
      refine ⟨r', ?_, domain, value⟩
      show _ = (if α.1 = Fin.last m then t sign else (E.raw sign α).lift)
      rw [if_pos leaf]
      exact tag
    · refine ⟨r, ?_, rfl, rfl⟩
      show _ = (if α.1 = Fin.last m then t sign else (E.raw sign α).lift)
      rw [if_neg leaf]
      exact hr
  | backgroundRaw l sign α =>
    by_cases leaf : α.1 = Fin.last m
    · obtain ⟨r', tag, domain, value⟩ := leaf_free (backgrounds l) sign leaf (t sign) r
      refine ⟨r', ?_, domain, value⟩
      show _ = (if α.1 = Fin.last m then t sign else (E.backgroundRaw l sign α).lift)
      rw [if_pos leaf]
      exact tag
    · refine ⟨r, ?_, rfl, rfl⟩
      show _ = (if α.1 = Fin.last m then t sign else (E.backgroundRaw l sign α).lift)
      rw [if_neg leaf]
      exact hr
  | background sign j l => exact ⟨r, hr, rfl, rfl⟩
  | logarithm sign j l => exact ⟨r, hr, rfl, rfl⟩
  | cutoff c => exact ⟨r, hr, rfl, rfl⟩

/-- A formula evaluation at other terminal marks, with the same jets. -/
def retagFormula {E : PacketEvaluation C T} {f : Hilbert16.Blueprint.PacketFormula C} {D : Set ℂ}
    (V : FormulaEvaluation E f D) :
    FormulaEvaluation (PacketEvaluation.retagTerminal E t marks backgrounds) f D where
  atom_domains := V.atom_domains
  jet := V.jet
  local_formula z hz := by
    obtain ⟨W, v, hW, hzW, atoms, regular, jets⟩ := V.local_formula z hz
    refine ⟨W, v, hW, hzW, fun a ha => ?_, regular, jets⟩
    obtain ⟨r, tag, sub, eq⟩ := atoms a ha
    obtain ⟨r', tag', domain, value⟩ := retag_atom t marks backgrounds E a r tag
    refine ⟨r', tag', ?_, ?_⟩
    · rw [domain]
      exact sub
    · rw [value]
      exact eq

theorem liftedDefect_congr {d : ℕ} {g : LiftedFunction Tag d} {D : Set ℂ} {input : ℂ → ComplexSpace d}
    {V V' : LiftedEvaluation g D input} (h : V'.jet = V.jet) (word : List (ComplexDerivativeSlot d))
    (direction : DefectDirection d) : liftedDefect V' word direction = liftedDefect V word direction := by
  cases direction <;> simp only [liftedDefect, h]

variable {ι : Type} {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  (tf : ι → Bool → Tag)

/-- The family of evaluations at other terminal marks. -/
abbrev retagFamily (E₀ : ∀ i, PacketEvaluation C (A.test i)) (i : ι) : PacketEvaluation C (A.test i) :=
  PacketEvaluation.retagTerminal (E₀ i) (tf i) marks backgrounds

def retagTransition {tr : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (U : UniformTransition A E tr H K) : UniformTransition A (retagFamily marks backgrounds tf E) tr H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation i := retagFormula (tf i) marks backgrounds (U.evaluation i)
  estimate := U.estimate

def retagBackgroundTransition {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundTransition A E l sign j M H K) :
    UniformBackgroundTransition A (retagFamily marks backgrounds tf E) l sign j M H K where
  truncation := U.truncation
  cutoff_positive := U.cutoff_positive
  truncation_terms := U.truncation_terms
  evaluation i := retagFormula (tf i) marks backgrounds (U.evaluation i)
  estimate := U.estimate
  zero_child := U.zero_child

def retagBackgroundLabelTransition {l : Fin m} {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    {H : RateThreshold m} {K : ℝ} (U : UniformBackgroundLabelTransition A E l sign j α M H K) :
    UniformBackgroundLabelTransition A (retagFamily marks backgrounds tf E) l sign j α M H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation i := retagFormula (tf i) marks backgrounds (U.evaluation i)
  estimate := U.estimate

theorem retagSafeColumn {E₀ : PacketEvaluation C T} {H : RateThreshold m} {K u : ℝ} (S : SafeColumn E₀ H K u) :
    SafeColumn (PacketEvaluation.retagTerminal E₀ t marks backgrounds) H K u :=
  ⟨S.growth, S.entering, S.background_growth, S.background_entering⟩

def retagSource {E₀ : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E₀ sign j H) : PacketSource (PacketEvaluation.retagTerminal E₀ t marks backgrounds) sign j H :=
  { S with }

def retagDecomposition {E₀ : PacketEvaluation C T} {sign : Bool} {j : Fin m} {a : PacketAtom C}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)} {H : RateThreshold m}
    (D : SourceDecomposition E₀ sign j a word direction H) :
    SourceDecomposition (PacketEvaluation.retagTerminal E₀ t marks backgrounds) sign j a word direction H where
  count := D.count
  source q := retagSource t marks backgrounds (D.source q)
  atom_domain := D.atom_domain
  exact_sum z hz := (congrFun (liftedDefect_congr (retag_atom_jet t marks backgrounds E₀ a) word direction) z).trans
    (D.exact_sum z hz)
  root_count := D.root_count

/-- **Uniform bounds at other terminal marks.** -/
def retagUniform (B : UniformPacketBounds A E) :
    UniformPacketBounds A (retagFamily marks backgrounds tf E) :=
  { B with
    safe_columns := fun i a ha hready => (B.safe_columns i a ha hready).imp
      fun _ hu => ⟨hu.1, retagSafeColumn (tf i) marks backgrounds hu.2⟩
    transition := fun tr htr => retagTransition marks backgrounds tf (B.transition tr htr)
    sources := fun i sign j a ha word hw direction =>
      retagDecomposition (tf i) marks backgrounds (B.sources i sign j a ha word hw direction) }

/-- A source of the bounds at other terminal marks is a source of the given bounds, with the same term. -/
def retagIndex {B : UniformPacketBounds A E} (src : PacketSourceIndex (retagUniform marks backgrounds tf B)) :
    PacketSourceIndex B where
  member := src.member
  sign := src.sign
  band := src.band
  atom := src.atom
  requested := src.requested
  word := src.word
  word_requested := src.word_requested
  direction := src.direction
  index := src.index

/-- The fixed source data at other terminal marks: the normalizations re-read, the join data kept. -/
def retagLossData {U : UniformPacketBounds A E} (D : FixedSourceLossData A E U) :
    FixedSourceLossData A (retagFamily marks backgrounds tf E) (retagUniform marks backgrounds tf U) where
  normalization i sign r hr := retagFormula (tf i) marks backgrounds (D.normalization i sign r hr)
  joinWeight := D.joinWeight
  joinWeight_nonnegative := D.joinWeight_nonnegative
  joinReserve := D.joinReserve
  joinReserve_positive := D.joinReserve_positive
  joinReserve_lt_one := D.joinReserve_lt_one
  join_precision_room src j hj := D.join_precision_room (retagIndex marks backgrounds tf src) j hj

theorem retagNumerical {U : UniformPacketBounds A E} {D : FixedSourceLossData A E U} {epsilon K : ℝ}
    {H : RateThreshold m} (N : NumericalSourceLossBounds A E U D epsilon K H) :
    NumericalSourceLossBounds A (retagFamily marks backgrounds tf E) (retagUniform marks backgrounds tf U)
      (retagLossData marks backgrounds tf D) epsilon K H where
  cost_large src := N.cost_large (retagIndex marks backgrounds tf src)
  cutoff_raw_loss src := N.cutoff_raw_loss (retagIndex marks backgrounds tf src)
  cutoff_background_raw_loss src := N.cutoff_background_raw_loss (retagIndex marks backgrounds tf src)
  cutoff_background_loss src := N.cutoff_background_loss (retagIndex marks backgrounds tf src)
  cutoff_rule_loss src := N.cutoff_rule_loss (retagIndex marks backgrounds tf src)
  cutoff_normalization_loss src := N.cutoff_normalization_loss (retagIndex marks backgrounds tf src)
  cutoff_scale_loss src := N.cutoff_scale_loss (retagIndex marks backgrounds tf src)
  join_normalization_loss src := N.join_normalization_loss (retagIndex marks backgrounds tf src)
  later_join_normalization_loss src := N.later_join_normalization_loss (retagIndex marks backgrounds tf src)
  join_factor_loss src := N.join_factor_loss (retagIndex marks backgrounds tf src)

/-- The numerical loss tails at other terminal marks. -/
theorem retagEvent {U : UniformPacketBounds A E} {D : FixedSourceLossData A E U}
    (h : FixedSourceLossEvent A E U D) :
    FixedSourceLossEvent A (retagFamily marks backgrounds tf E) (retagUniform marks backgrounds tf U)
      (retagLossData marks backgrounds tf D) := by
  intro epsilon hε
  obtain ⟨K₀, H₀, hH₀, hK⟩ := h epsilon hε
  exact ⟨K₀, H₀, hH₀, fun K H hK₀ hH => ⟨(hK K H hK₀ hH).1,
    fun hU => retagNumerical marks backgrounds tf ((hK K H hK₀ hH).2 hU)⟩⟩

/-- **Differentiated bounds at other terminal marks.** -/
def retagDifferentiated (B : DifferentiatedPacketBounds A E) :
    DifferentiatedPacketBounds A (retagFamily marks backgrounds tf E) where
  toUniformPacketBounds := retagUniform marks backgrounds tf B.toUniformPacketBounds
  fixedSourceLossData := retagLossData marks backgrounds tf B.fixedSourceLossData
  sourceLossEvent := retagEvent marks backgrounds tf B.sourceLossEvent
  background_transition l sign j tr htr hmatch :=
    retagBackgroundTransition marks backgrounds tf (B.background_transition l sign j tr htr hmatch)
  background_label_transition l sign j α tr htr hα hreq :=
    retagBackgroundLabelTransition marks backgrounds tf (B.background_label_transition l sign j α tr htr hα hreq)
  differentiated_background_join := B.differentiated_background_join

end Transport

section Cross

variable {ι : Type} {A : ControlledPacketTests F b R ι} {C' : PacketCore Tag F n b}
  {E : ∀ i, PacketEvaluation C (A.test i)} {E' : ∀ i, PacketEvaluation C' (A.test i)} (tf : ι → Bool → Tag)

/-- Cross losses at the sources of bounds at other terminal marks: the sources are the same. -/
theorem retagCross_target (marks' : TerminalMarksFree C'.toPacketAtlas)
    (backgrounds' : ∀ l, TerminalMarksFree (C'.backgroundAtlas l)) {U : UniformPacketBounds A E}
    {D : FixedSourceLossData A E U} {U' : UniformPacketBounds A E'} {w : ℝ}
    (h : FixedCrossLossEvent U D U' w) :
    FixedCrossLossEvent U D (retagUniform marks' backgrounds' tf U') w := by
  intro epsilon hε
  obtain ⟨K₀, H₀, hH₀, hK⟩ := h epsilon hε
  exact ⟨K₀, H₀, hH₀, fun K H hK₀ hH => ⟨(hK K H hK₀ hH).1,
    fun hU hU' src => (hK K H hK₀ hH).2 hU hU' (retagIndex marks' backgrounds' tf src)⟩⟩

/-- Cross losses of bounds at other terminal marks: their factors have the same jets. -/
theorem retagCross_source (marks : TerminalMarksFree C.toPacketAtlas)
    (backgrounds : ∀ l, TerminalMarksFree (C.backgroundAtlas l)) {U : UniformPacketBounds A E}
    {D : FixedSourceLossData A E U} {U' : UniformPacketBounds A E'} {w : ℝ}
    (h : FixedCrossLossEvent U D U' w) :
    FixedCrossLossEvent (retagUniform marks backgrounds tf U) (retagLossData marks backgrounds tf D) U' w := by
  intro epsilon hε
  obtain ⟨K₀, H₀, hH₀, hK⟩ := h epsilon hε
  exact ⟨K₀, H₀, hH₀, fun K H hK₀ hH => ⟨(hK K H hK₀ hH).1,
    fun hU hU' src => (hK K H hK₀ hH).2 hU hU' src⟩⟩

end Cross

section Joint

variable {s : ℕ} {A : PacketTuple C s} {O : PacketRequest m n k b} {ι : Type}
  {fam : ControlledPacketTests F b O ι} {E : ∀ i, PacketEvaluation C (fam.test i)}
  {Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)}

/-- The members read at the terminal marks `tf`. -/
abbrev retagMembers (tf : ι → Bool → Tag) (marks : ∀ e, TerminalMarksFree (A.core e).toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((A.core e).backgroundAtlas l))
    (Em₀ : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (i : ι) (e : Fin s) :
    PacketEvaluation (A.core e) (fam.test i) :=
  PacketEvaluation.retagTerminal (Em₀ i e) (tf i) (marks e) (backgrounds e)

/-- **Joint estimates with the members at other terminal marks.** -/
def retagJoint (tf : ι → Bool → Tag) (marks : ∀ e, TerminalMarksFree (A.core e).toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((A.core e).backgroundAtlas l))
    (J : AnalyticJointEstimates fam E Em) :
    AnalyticJointEstimates fam E (retagMembers tf marks backgrounds Em) where
  context := J.context
  member e := retagDifferentiated (marks e) (backgrounds e) tf (J.member e)
  commonThreshold := J.commonThreshold
  common_expressions := J.common_expressions
  ready_context := J.ready_context
  ready_member := J.ready_member
  joinWeight := J.joinWeight
  joinWeight_nonnegative := J.joinWeight_nonnegative
  context_weight := J.context_weight
  context_join_room := J.context_join_room
  member_join_room e src j hj := J.member_join_room e (retagIndex (marks e) (backgrounds e) tf src) j hj
  cross_context_member e := retagCross_target tf (marks e) (backgrounds e) (J.cross_context_member e)
  cross_member_context e := retagCross_source tf (marks e) (backgrounds e) (J.cross_member_context e)
  cross_member_member e e' := retagCross_source tf (marks e) (backgrounds e)
    (retagCross_target tf (marks e') (backgrounds e') (J.cross_member_member e e'))
  common_safe_columns i a ha hready := by
    obtain ⟨u, hu, hctx, hmem⟩ := J.common_safe_columns i a ha hready
    exact ⟨u, hu, hctx, fun e => retagSafeColumn (tf i) (marks e) (backgrounds e) (hmem e)⟩

end Joint

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.retagUniform
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.retagDifferentiated
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.retagJoint
