import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteAlignedFormation
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedPrepend
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrictRefl
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawLiveFormation
/-! # Serving finite formula evaluations with scheduled answers -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open private atOwnPower restrict_atPower_twice from Hilbert16.CleanRoom.Calculus.PreparedRouteAlignedFormation

variable {T Tag : Type} {m₀ k₀ n₀ m n k d s : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The scheduled law serves the actual evaluated list on the restricted
chart at its selected power and original coherence order.
Source: `04-calculus.tex:197–241,623–652,663–694,1068–1087`. -/
structure ScheduledPreparedEvaluationCut
    (V : ServedChart (Y 0).core) (order : ℕ) (fs : Fin s → PacketFormula (d + 1) n m k)
    (B : PacketRegimeWitness (Y 0).core) where
  evaluation : ScheduledPreparedEvaluation Y B fs
  power : ℝ
  lower : 2 < power
  upper : power ≤ (V.restrict evaluation.context).power
  near : ℕ → Set (ComplexSpace n)
  served : ScheduledPreparedListedOn ((V.restrict evaluation.context).atPower power lower upper)
    near order (fun i => (evaluation.fields i).core)

/-- A stored chart serves every requested finite formula evaluation
through its actual scheduled chart restriction.
Source: `04-calculus.tex:197–241,663–694,1068–1087`. -/
structure ScheduledPreparedEvaluationService
    (Y : Fin (d + 1) → RealPacketField Tag F n b) (B : PacketRegimeWitness (Y 0).core) where
  ready : ScheduledPreparedRawReady Y
  chart : ServedChart (Y 0).core
  near : ℕ → Set (ComplexSpace n)
  order : ℕ
  stored : ScheduledPreparedListedOn chart near order (fun i => (Y i).core)
  evaluate : ∀ s (fs : Fin s → PacketFormula (d + 1) n m k),
    (∀ i, Stage.wellFormed Y B (fs i)) → ScheduledPreparedEvaluationCut (Y := Y) chart order fs B

private theorem scheduled_listed_congr {l v : ℕ} {c : Space l}
    {C D : PacketCore Tag F l c} {V : ServedChart C} {U : ServedChart D}
    {near : ℕ → Set (ComplexSpace l)} {order : ℕ} {X X' : Fin v → PacketCore Tag F l c}
    (same : C = D) (chart : HEq V U) (members : X = X') (listed : ScheduledPreparedListedOn V near order X) :
    ScheduledPreparedListedOn U near order X' := by
  subst members same
  cases chart
  exact listed

/-- Reading stored slots, including an empty selection, uses the
original scheduled law on the stored chart. -/
def ScheduledPreparedEvaluationCut.ofSlots
    (ready : ScheduledPreparedRawReady Y)
    {V : ServedChart (Y 0).core} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
    (stored : ScheduledPreparedListedOn V near order (fun i => (Y i).core))
    (index : Fin s → Fin (d + 1)) :
    ScheduledPreparedEvaluationCut (Y := Y) V order (fun i => .base (index i)) B := by
  let ev : ScheduledPreparedEvaluation Y B (fun i => .base (index i)) :=
    ⟨ScheduledPreparedState.initial ready, index, fun _ _ _ => rfl⟩
  have head : (Y 0).core = (ev.fields 0).core := by rw [ScheduledPreparedEvaluation.fields, ev.slot_zero]; rfl
  have chart : HEq V (V.restrict ev.context) :=
    V.restrict_heq head (PacketRestriction.refl _) ev.context
  refine ⟨ev, V.power, V.room, le_rfl, near, ?_⟩
  change ScheduledPreparedListedOn ((V.restrict ev.context).atPower (V.restrict ev.context).power
    (V.restrict ev.context).room le_rfl) near order _
  rw [atOwnPower]
  exact scheduled_listed_congr head chart rfl (stored.select ev.slot)

/-- Each store takes its input from the selected scheduled law and
continues that chart at the same coherence order.
Source: `04-calculus.tex:197–241,409–429,623–652,663–673`. -/
def ScheduledPreparedFormationKeepsChartOn (source : RootCertificate P A) : Prop :=
  ∀ {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
    {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
    (H : ScheduledPreparedRawStack source free Y B) (ready : ScheduledPreparedRawReady Y)
    (V : ServedChart (Y 0).core)
    (near : ℕ → Set (ComplexSpace n)) (order : ℕ),
    ScheduledPreparedListedOn V near order (fun i => (Y i).core) →
    ∀ f : PacketFormula (d + 1) n m k, Stage.wellFormed Y B f →
      ∃ (read : ScheduledPreparedState.Reading Y B (f.value Y))
        (power : ℝ) (low : 2 < power) (high : power ≤ V.power) (near' : ℕ → Set (ComplexSpace n)),
        ScheduledPreparedListedOn ((V.restrict read.storedContext).atPower power low high)
          near' order (fun i => (read.stored i).core)

/-- The finite succession of formula stores serves the actual result
on the original chart restricted to its final power and product. -/
theorem ScheduledPreparedFormationKeepsChartOn.evaluate
    (formation : ScheduledPreparedFormationKeepsChartOn source)
    (H : ScheduledPreparedRawStack source free Y B) (ready : ScheduledPreparedRawReady Y)
    (V : ServedChart (Y 0).core)
    (near : ℕ → Set (ComplexSpace n)) (order : ℕ)
    (stored : ScheduledPreparedListedOn V near order (fun i => (Y i).core))
    (fs : Fin s → PacketFormula (d + 1) n m k) (valid : ∀ i, Stage.wellFormed Y B (fs i)) :
    Nonempty (ScheduledPreparedEvaluationCut (Y := Y) V order fs B) := by
  induction s generalizing d near with
  | zero =>
    have empty : fs = (fun i => .base (Fin.elim0 i)) := funext fun i => i.elim0
    rw [empty]
    exact ⟨ScheduledPreparedEvaluationCut.ofSlots ready stored Fin.elim0⟩
  | succ s ih =>
    obtain ⟨read, pow, low, high, nextNear, nextListed⟩ := formation H ready V near order stored (fs 0) (valid 0)
    let next := H.store (fs 0) (valid 0) read
    let nextChart := (V.restrict read.storedContext).atPower pow low high
    let rest (i : Fin s) := (fs i.succ).map Fin.castSucc id id id
    obtain ⟨cut⟩ := ih next read.stored_rawReady nextChart nextNear nextListed rest
      (fun i => read.stored_formula_wellFormed _ (valid i.succ))
    let ev := cut.evaluation.prepend read
    have same (i : Fin (d + 1 + (s + 1))) :
        ev.fields i = cut.evaluation.fields (ScheduledPreparedEvaluation.prependIndex d s i) :=
      cut.evaluation.prepend_fields read i
    have head : (cut.evaluation.fields 0).core = (ev.fields 0).core := by
      rw [same, ScheduledPreparedEvaluation.prependIndex_zero]
    have upper : cut.power ≤ pow := cut.upper
    have chart := restrict_atPower_twice V read.storedContext cut.evaluation.context ev.context
      head low high cut.lower upper
    refine ⟨⟨ev, cut.power, cut.lower, upper.trans high, cut.near, ?_⟩⟩
    exact scheduled_listed_congr head chart (funext fun i => congrArg RealPacketField.core (same i).symm)
      (cut.served.select (ScheduledPreparedEvaluation.prependIndex d s))

/-- Once a history has a scheduled chart, its chart-preserving stores
serve every finite formula evaluation of that history. -/
def ScheduledPreparedFormationKeepsChartOn.service
    (formation : ScheduledPreparedFormationKeepsChartOn source)
    (H : ScheduledPreparedRawStack source free Y B) (ready : ScheduledPreparedRawReady Y)
    (V : ServedChart (Y 0).core)
    (near : ℕ → Set (ComplexSpace n)) (order : ℕ)
    (stored : ScheduledPreparedListedOn V near order (fun i => (Y i).core)) :
    ScheduledPreparedEvaluationService Y B :=
  ⟨ready, V, near, order, stored, fun _ fs valid => (formation.evaluate H ready V near order stored fs valid).some⟩

#print axioms ScheduledPreparedEvaluationCut.ofSlots
#print axioms ScheduledPreparedFormationKeepsChartOn.evaluate
#print axioms ScheduledPreparedFormationKeepsChartOn.service

end Hilbert16.CleanRoom.Route
