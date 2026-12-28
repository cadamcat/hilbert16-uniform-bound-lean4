import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedFringe
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedRemainder
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedValue
import Hilbert16.CleanRoom.Calculus.ScheduledEarlierFringes
import Hilbert16.CleanRoom.Calculus.ScheduledGapNormalized
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.SourcePayments
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Induction over the original deleted children

The induction uses earlier bands and strictly smaller exponents of
the same transition. The finite order is independent of every
derivative word. The earlier bands pay precisely the gaps crossed
on the way to the current collar.
Source: `03-separation.tex:1053–1115,1211–1255,1335–1354`,
`04-calculus.tex:494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open JointGrowth JointGrowth.ReserveDraft.PreparedListAnswerData Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {R W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {O : FlagPacketResponse A seed}
  {d e f : DeletedChild C} {rate lead : ℝ}

def DeletedChild.Prior (e d : DeletedChild C) : Prop :=
  e.band < d.band ∨ (e.band = d.band ∧ e.sign = d.sign ∧ e.exponent < d.exponent)

theorem DeletedChild.Prior.trans (h : e.Prior d) (k : d.Prior f) : e.Prior f := by
  rcases h with h|⟨b, s, h⟩ <;> rcases k with k|⟨c, t, k⟩
  · exact Or.inl (h.trans k)
  · exact Or.inl (h.trans_eq c)
  · exact Or.inl (b.trans_lt k)
  · exact Or.inr ⟨b.trans c, s.trans t, h.trans k⟩

theorem DeletedChild.induction {P : DeletedChild C → Prop}
    (step : ∀ d, (∀ e, e.Prior d → P e) → P d) (d : DeletedChild C) : P d := by
  classical
  letI := Fintype.ofFinite (DeletedChild C)
  let earlier (t : DeletedChild C) := Finset.univ.filter (fun u : DeletedChild C => u.Prior t)
  have decrease (e d : DeletedChild C) (h : e.Prior d) : (earlier e).card < (earlier d).card := by
    refine Finset.card_lt_card ⟨?_, ?_⟩
    · exact fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.trans h⟩
    intro rev
    have self : e.Prior e := (Finset.mem_filter.mp (rev (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩))).2
    exact self.elim (lt_irrefl _) (fun x => lt_irrefl _ x.2.2)
  exact (measure (fun t => (earlier t).card)).wf.induction d fun t ih =>
    step t fun e h => ih e (decrease e t h)

theorem earlierTargets (ready : ∃ far, CommonFar A far ∧ ResponseAtTargets O far)
    (gaps : GapTransitionsAtBands R) (pay : (gapInventory C R).Refines W)
    (jets : ∀ e : DeletedChild C, e.Prior d → ∀ w ∈ R.derivatives, e.JetAt O w rate lead) :
    TargetChildJetsOn O R rate (earlierFringes O d.band lead) := by
  classical
  let I := {e : DeletedChild C // e.Prior d} × ↥R.derivatives
  letI : Fintype I := Fintype.ofFinite I
  choose M H nonneg common bound using fun t : I => jets t.1.val t.1.property t.2.val t.2.property
  obtain ⟨G, cg, read⟩ := Series.exists_common_threshold_of_finite A H common
  obtain ⟨N, cn, on⟩ := ready
  refine ⟨∑ t, M t, ⟨N.comparisons ++ G.comparisons⟩, Finset.sum_nonneg (fun t _ => nonneg t),
    cn.append cg, on.append G, ?_⟩
  intro i s j z next hit target earlier a child neg
  let e : DeletedChild C := ⟨s, j, next, a, child, neg⟩
  have before : e.Prior d := Or.inl (earlier.2 s j hit)
  refine ⟨e.domain O gaps pay i ⟨hit, (O.family.test i).cut_le_re_of_mem_room hit.1,
    (on i z target.left).2⟩, ?_⟩
  intro w hw
  let t : I := (⟨e, before⟩, ⟨w, hw⟩)
  have here : ForwardTarget A (H t) i z := ⟨target.1, target.2.1, read target.right.2.2 t⟩
  exact (bound t i z hit here earlier.1).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := M) (fun u _ => nonneg u)
      (Finset.mem_univ _)) (Real.exp_pos _).le)

#print axioms DeletedChild.induction
#print axioms earlierTargets

end Hilbert16.CleanRoom.Route
