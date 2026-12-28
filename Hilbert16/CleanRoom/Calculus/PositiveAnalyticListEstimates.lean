import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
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
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
/-! # Joint estimates of the frame and the members from the joint estimates of their list

The frame and the members of a tuple form a list of atoms on the frame, the frame first. At common
demands every atom is evaluated on one family, and the joint estimates of the list there give the
joint estimates of the frame and the members: the bounds of the atoms, the threshold of the list,
a join weight dominating those of the atoms, the cross losses of every atom at the sources of every
atom, and the common safe columns. When every source of the list is a cutoff source, the join rooms
and the join losses are void, so every join weight serves. A threshold of rates and gaps uses only
expressions of the family's own threshold.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.CleanRoom.JointGrowth
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-! ## The atoms -/

/-- The frame as an atom on itself. -/
def frameSelfAtom (C : PacketCore Tag F n b) : FrameAtom C :=
  ⟨C, rfl, rfl, rfl, rfl, rfl⟩

/-- A member of a tuple as an atom on the frame. -/
def memberAtom (A : PacketTuple C s) (e : Fin s) : FrameAtom C :=
  ⟨A.core e, A.backgroundAtlas e, A.background e, A.logarithm e, A.lift e, A.free_domain e⟩

/-- The frame and the members of a tuple, the frame first. -/
def analyticAtoms (A : PacketTuple C s) : Fin (s + 1) → FrameAtom C :=
  Fin.cons (frameSelfAtom C) (memberAtom A)

/-- The list request with the controls of `Q` and the common demands `S`. -/
def commonListRequest (v : ℕ) (Q S : PacketRequest m n k b) : ListRequest m n k v b :=
  ⟨Q, fun _ => S⟩

/-! ## Thresholds of rates and gaps, and loss constants -/

/-- A rate or gap expression is an expression of the threshold of every controlled family. -/
theorem exists_threshold_of_rateGap {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) {e : RateExpression m} (h : RateGapExpression e) :
    ∃ t ∈ T.threshold.comparisons, e = t.1 := by
  rcases h with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · obtain ⟨t, ht, h⟩ := T.logarithm_comparisons j
    exact ⟨t, ht, h.symm⟩
  · obtain ⟨t, ht, h⟩ := T.speed_comparisons j
    exact ⟨t, ht, h.symm⟩
  · obtain ⟨t, ht, h⟩ := T.gap_comparisons i j hij
    exact ⟨t, ht, h.symm⟩
  · obtain ⟨t, ht, h⟩ := T.speed_gap_comparisons i j hij
    exact ⟨t, ht, h.symm⟩

/-- A common far threshold uses only expressions of the family's threshold. -/
theorem commonFar_expressions {R : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι} {H : RateThreshold m} (h : CommonFar T H) :
    ∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 :=
  fun e he => exists_threshold_of_rateGap T (h e he)

/-- Numerical loss factors at a constant hold at every larger constant. -/
theorem numericalLossFactorsAt_const_mono {C' : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {T : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C' (T.test i)}
    {U : UniformPacketBounds T E} {D : FixedSourceLossData T E U} {ε c K : ℝ} {i : ι}
    {sign : Bool} {j : Fin m} {z : ℂ} {cost : ℝ}
    (h : NumericalLossFactorsAt U D ε c i sign j z cost) (hK : c ≤ K) :
    NumericalLossFactorsAt U D ε K i sign j z cost := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun sign' α hd word hw hz => (h1 sign' α hd word hw hz).trans (by linarith),
    fun sign' j' α l hl word hw hd hz => (h2 sign' j' α l hl word hw hd hz).trans (by linarith),
    fun l word hw => (h3 l word hw).trans (by linarith),
    fun r hr hb word hw => (h4 r hr hb word hw).trans (by linarith)⟩

/-! ## Joint estimates from the list -/

section List

variable {Q S : PacketRequest m n k b} {ι : Type} {v : ℕ} {Afam : ControlledPacketTests F b Q ι}
  {L : Fin v → FrameAtom C}

/-- At common demands, the cross losses of a list give the fixed cross-loss event of every atom
at the sources of every atom, at every join weight, when every source is a cutoff source. -/
theorem fixedCrossLossEvent_of_ownEstimates (J : OwnEstimates (commonListRequest v Q S) Afam L)
    (hcut : ∀ e (src : PacketSourceIndex (J.bounds e).toUniformPacketBounds),
      src.term.mechanism.joinIndex = none)
    (a a' : Fin v) (w : ℝ) :
    FixedCrossLossEvent (J.bounds a).toUniformPacketBounds (J.bounds a).fixedSourceLossData
      (J.bounds a').toUniformPacketBounds w := by
  intro ε hε
  obtain ⟨c, H, hc, hH, hcross⟩ := J.cross_losses ε hε
  refine ⟨c, H, commonFar_expressions hH, fun K H' hK hsub =>
    ⟨hc.trans hK, fun hU hU' src => ?_⟩⟩
  have hready : ∀ u, H'.Ready (Afam.test src.member).path u →
      (⟨(J.bounds a).threshold.comparisons ++ (J.bounds a').threshold.comparisons ++
        H.comparisons⟩ : RateThreshold m).Ready (Afam.test src.member).path u := by
    intro u hr x hx
    apply hr x
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hU x hx
      · exact hU' x hx
    · exact hsub x hx
  refine ⟨fun hnone z hz hr => numericalLossFactorsAt_const_mono
    ((hcross a a' src).1 hnone z hz (hready _ hr)) hK, fun j hj => ?_⟩
  exact ((Option.some_ne_none j) (hj.symm.trans (hcut a' src))).elim

/-- **Joint estimates of the frame and the members from the joint estimates of their list**, at
common demands, when every source of the list is a cutoff source. -/
def analyticJointEstimates_of_ownEstimates (A : PacketTuple C s)
    (J : OwnEstimates (commonListRequest (s + 1) Q S) Afam (analyticAtoms A))
    (hcut : ∀ e (src : PacketSourceIndex (J.bounds e).toUniformPacketBounds),
      src.term.mechanism.joinIndex = none) :
    AnalyticJointEstimates (A := A) (Afam.withItems S) (J.evaluation 0)
      (fun i e => J.evaluation e.succ i) where
  context := J.bounds 0
  member e := J.bounds e.succ
  commonThreshold := J.threshold
  common_expressions := J.threshold_expressions
  ready_context i u h := J.bounds_ready 0 i u h
  ready_member e i u h := J.bounds_ready e.succ i u h
  joinWeight := ∑ e, |(J.bounds e).fixedSourceLossData.joinWeight|
  joinWeight_nonnegative := Finset.sum_nonneg fun _ _ => abs_nonneg _
  context_weight := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun e => |(J.bounds e).fixedSourceLossData.joinWeight|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ 0))
  context_join_room src j hj := ((Option.some_ne_none j) (hj.symm.trans (hcut 0 src))).elim
  member_join_room e src j hj :=
    ((Option.some_ne_none j) (hj.symm.trans (hcut e.succ src))).elim
  cross_context_member e := fixedCrossLossEvent_of_ownEstimates J hcut 0 e.succ _
  cross_member_context e := fixedCrossLossEvent_of_ownEstimates J hcut e.succ 0 _
  cross_member_member e e' := fixedCrossLossEvent_of_ownEstimates J hcut e.succ e'.succ _
  common_safe_columns i a ha hready := by
    obtain ⟨u, hu, hcol⟩ := J.safe_columns i a ha hready
    exact ⟨u, hu, hcol 0, fun e => hcol e.succ⟩

end List

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.fixedCrossLossEvent_of_ownEstimates
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.analyticJointEstimates_of_ownEstimates
