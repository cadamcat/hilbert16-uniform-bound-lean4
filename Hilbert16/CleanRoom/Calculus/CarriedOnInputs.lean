import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
/-! # Carried families on the same inputs

A family on the same free paths, reference backgrounds and ordinary references, with the same side powers and later
rays, is carried by the chart which carries the given family. Its request asks its own ordinary Taylor control.
Source: `02-flags.tex:305–336,659–697`; `03-separation.tex:91–112`; `04-calculus.tex:46–77,663–694`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {W W' : PacketRequest m n k b} {ι : Type}

/-- The free rules read the free logarithms, the anchor, the marks and the real scales of the path. -/
theorem TunedFreeRules.on_same_path {P Q : FreePath F} (h : TunedFreeRules P) (free : Q.freeLog = P.freeLog)
    (anchor : Q.anchor = P.anchor) (marks : Q.uncappedAnchor = P.uncappedAnchor)
    (real : Q.referenceLog = P.referenceLog) : TunedFreeRules Q := by
  obtain ⟨A, q, B, tuning, rules, small⟩ := h
  have scale : Q.scale = P.scale := by
    funext j u
    simp only [FreePath.scale, real]
  refine ⟨A, q, B, tuning, fun l => ?_, small⟩
  simpa only [GlobalFreeNodeRule, free, anchor, marks, scale] using rules l

section

open Filter
open scoped Topology

/-- The rules pass to a path with the same free logarithms, anchor, marks and reference logarithms which may start
earlier, when the free reference logarithms of the first path increase after its start and that start lies before the
cut: the column is raised to that start when it lies before it. Source: `02-flags.tex:286–336`. -/
theorem ExplicitRulesTo.of_sameRaised {P Q : FreePath F} {cut : ℝ} (h : ExplicitRulesTo P cut)
    (free : Q.freeLog = P.freeLog) (anchor : Q.anchor = P.anchor) (marks : Q.uncappedAnchor = P.uncappedAnchor)
    (real : Q.referenceLog = P.referenceLog)
    (rising : ∀ l, MonotoneOn (P.referenceLog (F.freeNode l)) (Set.Ioi P.start)) (started : P.start ≤ cut) :
    ExplicitRulesTo Q cut := by
  obtain ⟨A, q, B, tuning, rules, small, dependent, low, column⟩ := h
  have limit (l : Fin k) : Tendsto (P.referenceLog (F.freeNode l)) (𝓝[>] P.start)
      (𝓝 (P.referenceLog (F.freeNode l) P.start)) :=
    ((P.referenceLog_smooth _).continuous.tendsto P.start).mono_left nhdsWithin_le_nhds
  have fromStart (l : Fin k) (u : ℝ) (after : P.start ≤ u) :
      P.referenceLog (F.freeNode l) P.start ≤ P.referenceLog (F.freeNode l) u := by
    rcases after.eq_or_lt with same | later
    · subst same
      exact le_rfl
    refine le_of_tendsto (limit l) ?_
    filter_upwards [Ioo_mem_nhdsGT later] with w hw
    exact rising l hw.1 later hw.2.le
  obtain ⟨c, hc⟩ : ∃ c, c = max (P.anchor - B) P.start := ⟨_, rfl⟩
  have startC : P.start ≤ c := by
    rw [hc]
    exact le_max_right _ _
  have raised (l : Fin k) : P.referenceLog (F.freeNode l) (P.anchor - B) ≤ P.referenceLog (F.freeNode l) c := by
    rcases le_total (P.anchor - B) P.start with before | after
    · rw [hc, max_eq_right before]
      refine ge_of_tendsto (limit l) ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact low l w hw (before.trans hw.le)
    · exact le_of_eq (by rw [hc, max_eq_left after])
  have moved : P.anchor - (P.anchor - c) = c := sub_sub_cancel _ _
  have scale : Q.scale = P.scale := by
    funext j u
    simp only [FreePath.scale, real]
  have rules' (l : Fin k) : GlobalFreeNodeRule A q P (P.anchor - c) tuning l := by
    rcases rules l with last | ⟨next, order, uncapped | ⟨d, child, owner, positive, gap, cap, unmarked, rest⟩⟩ | chain
    · exact Or.inl last
    · exact Or.inr (Or.inl ⟨next, order, Or.inl uncapped⟩)
    · refine Or.inr (Or.inl ⟨next, order, Or.inr ⟨d, child, owner, positive, gap, ?_, unmarked, rest⟩⟩)
      have positiveScale : 0 < P.scale (F.freeNode child) (P.anchor - B) := by
        unfold FreePath.scale
        exact Real.exp_pos _
      have larger :
          P.scale (F.freeNode child) (P.anchor - B) ≤ P.scale (F.freeNode child) (P.anchor - (P.anchor - c)) := by
        unfold FreePath.scale
        rw [moved]
        exact Real.exp_le_exp.mpr (raised child)
      exact (Real.rpow_le_rpow_of_nonpos positiveScale larger (by norm_num)).trans cap
    · exact Or.inr (Or.inr chain)
  refine ⟨A, q, P.anchor - c, tuning, fun l => ?_, small, fun i notFree => (congrFun marks i).trans (dependent i notFree),
    fun l u _ forward => ?_, ?_⟩
  · simpa only [GlobalFreeNodeRule, free, anchor, marks, scale] using rules' l
  · rw [anchor, moved] at forward
    rw [real, anchor, moved]
    rcases startC.eq_or_lt with same | after
    · rw [← same] at forward ⊢
      exact fromStart l u forward
    · exact rising l after (after.trans_le forward) forward
  · rw [anchor, moved, hc]
    exact max_le column started

end

variable {room : Set (Space (n + k))} {background : Space (n + k) → Space m} {sidePower : ℝ}
  {A : ControlledPacketTests F b W ι} {B : ControlledPacketTests F b W' ι}

/-- A family on the same inputs with later rays is carried by the same chart. -/
theorem CarriedFamily.on_inputs (h : CarriedFamily room background sidePower A)
    (same : ∀ i, (A.test i).SameInputs (B.test i))
    (reference : ∀ i, (B.test i).ordinary.real_reference = (A.test i).ordinary.real_reference)
    (side : ∀ i, (B.test i).geometry.sidePower = (A.test i).geometry.sidePower)
    (later : ∀ i, (A.test i).workingAnchor - W.backstep ≤ (B.test i).workingAnchor - W'.backstep)
    (taylor : Nonempty (OrdinaryTaylorControl B W'.taylorOrder)) : CarriedFamily room background sidePower B where
  tuned i := ((h.tuned i).mono (later i)).of_sameRaised (same i).1.symm (same i).2.2.2.2.1.symm
    (same i).2.2.2.1.symm (same i).2.1.symm (fun l => Hilbert16.CleanRoom.FreePath.monotoneOn_freeReferenceLog _ (h.tuned i).tuned.follows l)
    ((A.test i).path_backstep.trans (later i))
  side_power i := (side i).trans_le (h.side_power i)
  references i t past := by
    have old := h.references i t ((later i).trans_lt past)
    rw [reference i, ← (same i).1, ← (same i).2.2.1]
    exact old
  taylor := taylor

/-- The members of a carried family are carried. -/
theorem CarriedFamily.reindex {κ : Type} (h : CarriedFamily room background sidePower A) (index : κ → ι)
    (taylor : Nonempty (OrdinaryTaylorControl (A.reindex index) W.taylorOrder)) :
    CarriedFamily room background sidePower (A.reindex index) where
  tuned a := h.tuned (index a)
  side_power a := h.side_power (index a)
  references a := h.references (index a)
  taylor := taylor

#print axioms ExplicitRulesTo.of_sameRaised
#print axioms CarriedFamily.on_inputs
#print axioms CarriedFamily.reindex

end Hilbert16.Blueprint
