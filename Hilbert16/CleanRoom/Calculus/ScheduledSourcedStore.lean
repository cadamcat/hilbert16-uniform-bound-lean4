import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.ScheduledAtomStore
import Hilbert16.CleanRoom.Calculus.ScheduledChartFormulaFormation
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFrame
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.LocalElimination.TestLaws
/-! # Storing an occurrence on an unchanged ordinary product

The entry is kept on the actual chart of the calculation. When
the ordinary domain is unchanged there is no need to discard any
initial anchors. The longer list keeps the selected source data
of all the earlier occurrences.
Source: `04-calculus.tex:191–241,356–432,623–652,1068–1087`. -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula.ScheduledPreparedState

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.LocalElimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft Hilbert16.CleanRoom.Route

variable {Tag : Type} {m n k d s : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {V : ServedChart (Y 0).core} {order : ℕ} {S : ScheduledPreparedState Y B}

def Sourced (S : ScheduledPreparedState Y B) (V : ServedChart (Y 0).core) (order : ℕ) : Prop :=
  ∃ input : S.ChartOperands V order,
    Nonempty (ScheduledSourcedChart ((V.restrict S.context).atPower input.power input.low input.high)
      input.near order input.members)

def SourcedRead (S : ScheduledPreparedState Y B) (V : ServedChart (Y 0).core)
    (order : ℕ) (v : Space (n + k) → ℝ) : Prop :=
  ∃ read : S.CalculationRead v, read.next.Sourced V order

theorem Sourced.listed (input : S.Sourced V order) : S.ListedBelow V order := by
  obtain ⟨X, _⟩ := input
  exact ⟨X.power, X.low, X.high, X.near, X.count, X.members, X.index, X.member_eq, X.room, X.law⟩

theorem SourcedRead.read {v : Space (n + k) → ℝ} (input : S.SourcedRead V order v) :
    S.ReadsOnChart V order v := by
  obtain ⟨read, sources⟩ := input
  exact ⟨read, sources.listed⟩

theorem sourced_of_selection (p : ℝ) (low : 2 < p) (high : p ≤ V.power)
    {near : ℕ → Set (ComplexSpace n)} {C : PacketCore Tag F n b} {chart : ServedChart C}
    {L : Fin s → FrameAtom C} (H : ScheduledSourcedChart chart near order L)
    (frame : C = (S.fields 0).core) (eq : HEq chart ((V.restrict S.context).atPower p low high))
    (index : Fin (S.count + 1) → Fin s) (cores : ∀ i, (L (index i)).core = (S.fields i).core) :
    S.Sourced V order := by
  subst C
  have same := eq_of_heq eq
  subst chart
  exact ⟨⟨p, low, high, near, s, L, index, cores, H.covers, H.law⟩, ⟨H⟩⟩

theorem sourced_initial (ready : ScheduledPreparedRawReady Y)
    {near : ℕ → Set (ComplexSpace n)} {L : Fin s → FrameAtom (Y 0).core}
    (H : ScheduledSourcedChart V near order L)
    (index : Fin (d + 1) → Fin s) (same : ∀ i, (L (index i)).core = (Y i).core) :
    (initial (A := B) ready).Sourced V order := by
  refine sourced_of_selection V.power V.room le_rfl H rfl ?_ index same
  cases V
  rfl

set_option maxHeartbeats 3200000 in
theorem readAtSameProduct (input : S.ChartOperands V order)
    (common : ∃ U, CommonFrameRooms V U) {v : Space (n + k) → ℝ}
    (out : FrameAtom (S.fields 0).core)
    (H : ScheduledSourcedChart ((V.restrict S.context).atPower input.power input.low input.high)
      input.near order (Fin.snoc input.members out))
    (restrict : PacketRestriction (S.fields 0).core out.core)
    (actual : EqOn out.core.realFunction (fun x => (v x : ℂ)) out.core.realDomain) :
    S.SourcedRead V order v := by
  let L : Fin (input.count + 1) → FrameAtom (S.fields 0).core := Fin.snoc input.members out
  let slot : Fin (S.count + 1 + 1) → Fin (input.count + 1) :=
    Fin.snoc (fun i => (input.index i).castSucc) (Fin.last input.count)
  have last : (L (Fin.last input.count)).core = out.core :=
    congrArg FrameAtom.core (Fin.snoc_last _ _)
  have domain : out.core.realDomain = (S.fields 0).core.realDomain := by
    rw [← last]
    exact Subset.antisymm (H.law.inside _) (H.covers _)
  obtain ⟨area, fixed⟩ := common
  have record : ScheduledPreparedRecorded (S.fields 0).core (fun i => (L (slot i)).core) :=
    H.recorded slot ⟨area, (fixed.restrict S.context).atPower input.low input.high⟩
  have complex : ComplexDatumLaw out.core := by
    rw [← last]
    have atLast := record.complex (Fin.last (S.count + 1))
    simpa only [slot, Fin.snoc_last] using atLast
  let Q := realize out.core complex (fun x hx => by rw [actual hx, Complex.ofReal_im])
  let fields : Fin (S.count + 1 + 1) → RealPacketField Tag F n b := Fin.snoc S.fields Q
  have kept (i : Fin (S.count + 1)) : fields i.castSucc = S.fields i := Fin.snoc_castSucc _ _ _
  have output : fields (Fin.last (S.count + 1)) = Q := Fin.snoc_last _ _
  have first : fields 0 = S.fields 0 := kept 0
  have cores (i) : (L (slot i)).core = (fields i).core := by
    induction i using Fin.lastCases with
    | last => rw [output]; simp only [slot, Fin.snoc_last]; exact last
    | cast i =>
      rw [kept]
      simp only [slot, L, Fin.snoc_castSucc]
      exact input.member_eq i
  have ready : ScheduledPreparedRawReady fields := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [first, ← show (fun i => (L (slot i)).core) = (fun i => (fields i).core) from funext cores]
      exact record
    · rw [first]
      exact S.ready.2.1
    · intro i
      change PacketRestriction (fields 0).core (fields i).core
      rw [first]
      induction i using Fin.lastCases with
      | last => rw [output]; exact restrict
      | cast i => rw [kept]; exact S.ready.2.2.1 i
    · intro i
      rw [first]
      induction i using Fin.lastCases with
      | last => rw [output]; exact domain
      | cast i => rw [kept]; exact S.ready.2.2.2 i
  have regime : ∃ T : PacketRegimeWitness (fields 0).core, ∀ a, T.point a = B.point (a + S.skipped) := by
    rw [first]
    exact ⟨S.regime, S.anchors⟩
  obtain ⟨T, anchors⟩ := regime
  have frame : PacketRestriction (Y 0).core (fields 0).core := by rw [first]; exact S.context
  let next : ScheduledPreparedState Y B :=
    ⟨S.count + 1, fields, T, ready, Fin.castSucc ∘ S.original,
      by rw [Function.comp_apply, S.first]; rfl, frame,
      fun i => by rw [Function.comp_apply, kept]; exact S.original_core i,
      fun i => by rw [Function.comp_apply, kept, first]; exact S.value i, S.skipped, anchors⟩
  have value : EqOn (fields (Fin.last (S.count + 1))).value v (fields 0).core.realDomain := by
    rw [first, output, ← domain]
    exact fun _ hx => (congrArg Complex.re (actual hx)).trans (Complex.ofReal_re _)
  have change : S.Retains next :=
    ⟨Fin.castSucc, by change (fields 0).core.realDomain ⊆ _; rw [first],
      fun i => by change EqOn (fields i.castSucc).value _ _; rw [kept]; exact fun _ _ => rfl⟩
  refine ⟨⟨⟨next, Fin.last (S.count + 1), value⟩, change⟩,
    sourced_of_selection input.power input.low input.high H (congrArg RealPacketField.core first.symm) ?_ slot cores⟩
  change HEq _ ((V.restrict frame).atPower input.power input.low input.high)
  have aligned {K : PacketCore Tag F n b} (eq : (S.fields 0).core = K)
      (step : PacketRestriction (Y 0).core K) :
      HEq ((V.restrict S.context).atPower input.power input.low input.high)
        ((V.restrict step).atPower input.power input.low input.high) := by
    subst K
    rfl
  exact aligned (congrArg RealPacketField.core first.symm) frame

#print axioms sourced_initial
#print axioms readAtSameProduct

end Hilbert16.CleanRoom.PacketFormula.ScheduledPreparedState
