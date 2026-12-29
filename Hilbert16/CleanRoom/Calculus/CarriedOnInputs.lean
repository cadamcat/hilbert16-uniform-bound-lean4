import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
/-! # Carried families on the same inputs

A family on the same free paths, reference backgrounds and ordinary references, with the same side powers and later
rays, is carried by the chart which carries the given family. Its request asks its own ordinary Taylor control.
Source: `02-flags.tex:305–336,659–697`; `03-separation.tex:91–112`; `04-calculus.tex:46–77,663–694`. -/

noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {W W' : PacketRequest m n k b} {ι : Type}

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

end Hilbert16.Blueprint
