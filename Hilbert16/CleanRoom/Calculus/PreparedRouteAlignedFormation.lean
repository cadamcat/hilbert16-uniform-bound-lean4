import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteEvaluatedSolves
import Hilbert16.CleanRoom.Calculus.PreparedRouteFiniteFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteListedOn
import Hilbert16.CleanRoom.Calculus.PreparedRouteOperations
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawStack
import Hilbert16.CleanRoom.Calculus.PreparedRouteReaders
import Hilbert16.CleanRoom.Calculus.PreparedRouteReplayStoredFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteStore
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrictRefl
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Serving the actual formula stores on one chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ k₀ n₀ m n k q d s : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {u : Space q} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {later : LaterWordsFamily} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}

/-- Formation gives a prepared list at the chart and coherence order
selected by the final record.
Source: `04-calculus.tex:197–241,623–652,1068–1087`. -/
theorem PreparedFormationOn.evaluateListed (formation : PreparedFormationOn later source)
    (H : PreparedRawStack later source free Y B) (fs : Fin s → PacketFormula (d + 1) (n + q) m k)
    (valid : ∀ i, Stage.wellFormed Y B (fs i)) :
    ∃ (ev : PreparedEvaluation (@later m (n + q) k (Fin.append b u)) Y B fs)
      (V : ServedChart (ev.fields 0).core) (near : ℕ → Set (ComplexSpace (n + q))) (order : ℕ),
      PreparedListedOn (@later m (n + q) k (Fin.append b u)) V near order (fun i => (ev.fields i).core) := by
  obtain ⟨ev⟩ := formation.evaluateList H fs valid
  obtain ⟨chart, near, order, listed⟩ := ev.ready.1.exists_preparedListedOn
  exact ⟨ev, chart, near, order, listed⟩

private theorem listed_congr {l v : ℕ} {c : Space l}
    {C D : PacketCore Tag F l c} {V : ServedChart C} {U : ServedChart D}
    {W : PacketRequest m l k c → PacketRequest m l k c → Prop}
    {near : ℕ → Set (ComplexSpace l)} {order : ℕ} {X X' : Fin v → PacketCore Tag F l c}
    (same : C = D) (chart : HEq V U) (members : X = X') (listed : PreparedListedOn W V near order X) :
    PreparedListedOn W U near order X' := by
  subst members same
  cases chart
  exact listed

private theorem atOwnPower {l : ℕ} {c : Space l} {C : PacketCore Tag F l c} (V : ServedChart C) :
    V.atPower V.power V.room le_rfl = V := by
  cases V
  rfl

/-- A list of selections from the stored slots uses the stored chart and
the original coherence order, including for an empty list.
Source: `04-calculus.tex:223–241,663–673`. -/
def PreparedEvaluationCut.ofSlots
    (ready : PreparedRawReady (@later m (n + q) k (Fin.append b u)) Y)
    {V : ServedChart (Y 0).core} {near : ℕ → Set (ComplexSpace (n + q))} {order : ℕ}
    (stored : PreparedListedOn (@later m (n + q) k (Fin.append b u)) V near order (fun i => (Y i).core))
    (index : Fin s → Fin (d + 1)) :
    PreparedEvaluationCut (Y := Y) (@later m (n + q) k (Fin.append b u)) V order
      (fun i => .base (index i)) B := by
  let ev : PreparedEvaluation (@later m (n + q) k (Fin.append b u)) Y B (fun i => .base (index i)) :=
    ⟨PreparedState.initial ready, index, fun _ _ _ => rfl⟩
  have head : (Y 0).core = (ev.fields 0).core := by rw [PreparedEvaluation.fields, ev.slot_zero]; rfl
  have chart : HEq V (V.restrict ev.context) :=
    (V.restrict_heq head (PacketRestriction.refl _) ev.context)
  refine ⟨ev, V.power, V.room, le_rfl, near, ?_⟩
  have own := atOwnPower (V.restrict ev.context)
  have result := listed_congr head chart rfl (stored.select ev.slot)
  change PreparedListedOn _ ((V.restrict ev.context).atPower (V.restrict ev.context).power
    (V.restrict ev.context).room le_rfl) near order _
  rw [own]
  exact result

/-- The selected old context is restricted to the real room of the store. -/
theorem _root_.Hilbert16.CleanRoom.PacketFormula.PreparedState.Reading.storedContext {l e : ℕ} {c : Space l}
    {X : Fin (e + 1) → RealPacketField Tag F l c} {B' : PacketRegimeWitness (X 0).core}
    {W : PacketRequest m l k c → PacketRequest m l k c → Prop} {ready : PreparedRawReady W X}
    {v : Space (l + k) → ℝ} (read : (PreparedState.initial (A := B') ready).Reading v) :
    PacketRestriction (X 0).core (read.stored 0).core :=
  read.stored_zero.symm ▸ read.next.context

/-- A single actual store continues the already selected list law on the
restricted chart at its own power and the same coherence order.
Source: `04-calculus.tex:197–241,409–429,623–652,663–673`. -/
def PreparedFormationKeepsChartOn (later : LaterWordsFamily) (source : RootCertificate P A) : Prop :=
  ∀ {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
    {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
    (H : PreparedRawStack later source free Y B) (V : ServedChart (Y 0).core)
    (near : ℕ → Set (ComplexSpace n)) (order : ℕ),
    PreparedListedOn (@later m n k b) V near order (fun i => (Y i).core) →
    ∀ f : PacketFormula (d + 1) n m k, Stage.wellFormed Y B f →
      ∃ (read : (PreparedState.initial (A := B) H.ready).Reading (f.value Y))
        (power : ℝ) (low : 2 < power) (high : power ≤ V.power) (near' : ℕ → Set (ComplexSpace n)),
        PreparedListedOn (@later m n k b) ((V.restrict read.storedContext).atPower power low high)
          near' order (fun i => (read.stored i).core)

/-- The selected room service depends on the chart data, which the
restriction of the frame keeps.
Source: `04-calculus.tex:34–77,223–241,623–652`. -/
theorem preparedRoomServices_restrict {C D : PacketCore Tag F n b} (V : ServedChart C)
    (cut : PacketRestriction C D) {near : ℕ → Set (ComplexSpace n)}
    (service : PreparedRoomServices V near) : PreparedRoomServices (V.restrict cut) near :=
  service

/-- An operation on the selected chart gives a store at that chart and
order. The prepared joint record and the formed list concern the same
product and the same output field.
Source: `04-calculus.tex:197–241,409–429,623–652`. -/
theorem exists_reading_of_listedAppend
    {X : Fin (d + 1) → RealPacketField Tag F n b} {B' : PacketRegimeWitness (X 0).core}
    {W : PacketRequest m n k b → PacketRequest m n k b → Prop} (ready : PreparedRawReady W X)
    {V : ServedChart (X 0).core} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
    {v : Space (n + k) → ℝ} {spec : PacketCore Tag F n b → Prop} {K : PacketCore Tag F n b}
    (done : Calculation.RouteOperationDone W (fun i => (X i).core) B' v spec K)
    (inside : ∀ i, Inside (X i).core K.ordinaryDomain K.freeDomain)
    (record : PreparedRecorded W (recut (X 0).core K.ordinaryDomain K.freeDomain (inside 0))
      (Fin.snoc (fun i => recut (X i).core K.ordinaryDomain K.freeDomain (inside i)) K))
    (listed : PreparedListedOn W (V.recut (inside 0)) near order
      (Fin.snoc (fun i => recut (X i).core K.ordinaryDomain K.freeDomain (inside i)) K)) :
    ∃ read : (PreparedState.initial (A := B') ready).Reading v,
      PreparedListedOn W (V.restrict read.storedContext) near order (fun i => (read.stored i).core) := by
  let start := PreparedState.initial (A := B') ready
  obtain ⟨next, keep, slot, original, restrictions, last⟩ := start.exists_append done inside record
  have room (i : Fin (next.count + 1)) : (next.fields 0).core.realDomain ⊆ (next.fields i).core.realDomain :=
    (next.ready.2.2.2 i).symm.subset
  let read : start.Reading v :=
    ⟨next, ⟨keep, (room (keep 0)).trans (restrictions 0).domain_subset,
      fun i x hx => (restrictions i).value x (room (keep i) hx)⟩, slot,
      fun x hx => by
        have within := room slot hx
        rw [last] at within ⊢
        exact done.field_value within⟩
  have old (i : Fin (d + 1)) : (read.stored i.castSucc).core =
      recut (X i).core K.ordinaryDomain K.freeDomain (inside i) := by
    change (next.fields (Fin.snoc (α := fun _ => Fin (next.count + 1)) next.original slot i.castSucc)).core = _
    rw [Fin.snoc_castSucc]
    obtain ⟨cut, eq⟩ := next.original_core i
    have restrict : ProductRestriction (X i) (next.fields (next.original i)) K.ordinaryDomain K.freeDomain := by
      rw [original]
      exact restrictions i
    have sameRecut {U : Set (Space n)} {S : Set (Space k)} (ordinary : U = K.ordinaryDomain)
        (free : S = K.freeDomain) (cut : Inside (X i).core U S) :
        recut (X i).core U S cut = recut (X i).core K.ordinaryDomain K.freeDomain (inside i) := by
      subst U S
      rfl
    exact eq.trans (sameRecut restrict.ordinary_eq restrict.free_eq cut)
  have zero : (0 : Fin (d + 1)).castSucc = 0 := Fin.ext rfl
  have head : recut (X 0).core K.ordinaryDomain K.freeDomain (inside 0) = (read.stored 0).core := by
    simpa only [zero] using (old 0).symm
  have sameChart {E : PacketCore Tag F n b}
      (same : recut (X 0).core K.ordinaryDomain K.freeDomain (inside 0) = E)
      (cut : PacketRestriction (X 0).core E) :
      HEq (V.recut (inside 0)) (V.restrict cut) := by
    subst E
    rfl
  refine ⟨read, listed_congr head (sameChart head read.storedContext) ?_ listed⟩
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, read.stored_last]
    exact (congrArg RealPacketField.core last).symm
  | cast i =>
    rw [Fin.snoc_castSucc, old]

/-- A chart-preserving formation law supplies the corresponding real
read on each reached product. -/
theorem PreparedFormationKeepsChartOn.formation (formed : PreparedFormationKeepsChartOn later source) :
    PreparedFormationOn later source := by
  intro Tag m n k d F b free Y B H f valid
  obtain ⟨V, near, order, listed⟩ := H.ready.1.exists_preparedListedOn
  obtain ⟨read, _, _, _, _, _⟩ := formed H V near order listed f valid
  exact ⟨read⟩

private theorem restrict_atPower_twice {l : ℕ} {c : Space l}
    {C D E E' : PacketCore Tag F l c} (V : ServedChart C)
    (h : PacketRestriction C D) (j : PacketRestriction D E) (j' : PacketRestriction C E')
    (same : E = E') {p r : ℝ} (pl : 2 < p) (pu : p ≤ V.power)
    (rl : 2 < r) (ru : r ≤ p) :
    HEq ((((V.restrict h).atPower p pl pu).restrict j).atPower r rl ru)
      ((V.restrict j').atPower r rl (ru.trans pu)) := by
  subst same
  rfl

/-- The same chart and coherence order pass through all the stores of the
finite evaluation. The chosen power can decrease at each store.
Source: `04-calculus.tex:197–241,623–652,663–673,1068–1087`. -/
theorem PreparedFormationKeepsChartOn.evaluate (formation : PreparedFormationKeepsChartOn later source)
    (H : PreparedRawStack later source free Y B) (V : ServedChart (Y 0).core)
    (near : ℕ → Set (ComplexSpace (n + q))) (order : ℕ)
    (stored : PreparedListedOn (@later m (n + q) k (Fin.append b u)) V near order (fun i => (Y i).core))
    (fs : Fin s → PacketFormula (d + 1) (n + q) m k) (valid : ∀ i, Stage.wellFormed Y B (fs i)) :
    Nonempty (PreparedEvaluationCut (Y := Y) (@later m (n + q) k (Fin.append b u)) V order fs B) := by
  induction s generalizing d near with
  | zero =>
    have empty : fs = (fun i => .base (Fin.elim0 i)) := funext fun i => i.elim0
    rw [empty]
    exact ⟨PreparedEvaluationCut.ofSlots H.ready stored Fin.elim0⟩
  | succ s ih =>
    obtain ⟨read, pow, low, high, nextNear, nextListed⟩ := formation H V near order stored (fs 0) (valid 0)
    let next := H.store H.ready (fs 0) (valid 0) read
    let nextChart := (V.restrict read.storedContext).atPower pow low high
    let rest (i : Fin s) := (fs i.succ).map Fin.castSucc id id id
    obtain ⟨cut⟩ := ih next nextChart nextNear nextListed rest
      (fun i => read.stored_formula_wellFormed _ (valid i.succ))
    let ev := cut.evaluation.prepend read
    have same (i : Fin (d + 1 + (s + 1))) :
        ev.fields i = cut.evaluation.fields (PreparedEvaluation.prependIndex d s i) :=
      cut.evaluation.prepend_fields read i
    have head : (cut.evaluation.fields 0).core = (ev.fields 0).core := by
      rw [same, PreparedEvaluation.prependIndex_zero]
    have upper : cut.power ≤ pow := cut.upper
    have chart := restrict_atPower_twice V read.storedContext cut.evaluation.context ev.context
      head low high cut.lower upper
    refine ⟨⟨ev, cut.power, cut.lower, upper.trans high, cut.near, ?_⟩⟩
    exact listed_congr head chart (funext fun i => congrArg RealPacketField.core (same i).symm)
      (cut.served.select (PreparedEvaluation.prependIndex d s))

/-- The prepared record supplies the stored chart and order. The
chart-preserving stores serve every finite evaluation on that chart.
Source: `04-calculus.tex:197–241,663–673,1068–1087`. -/
theorem PreparedFormationKeepsChartOn.service (formation : PreparedFormationKeepsChartOn later source)
    (H : PreparedRawStack later source free Y B) :
    Nonempty (PreparedEvaluationService (@later m (n + q) k (Fin.append b u)) Y B) := by
  obtain ⟨V, near, order, stored⟩ := H.ready.1.exists_preparedListedOn
  exact ⟨⟨V, near, order, stored, fun _ fs valid =>
    (formation.evaluate H V near order stored fs valid).some⟩⟩

theorem preparedServedHistories_of_keepsChart (formation : PreparedFormationKeepsChartOn later source) :
    PreparedServedHistories later source :=
  fun H => formation.service (.start H)

theorem preparedRawServedLists_of_keepsChart (formation : PreparedFormationKeepsChartOn later source) :
    PreparedRawServedLists later source :=
  fun H _ => formation.service H

#print axioms PreparedFormationOn.evaluateListed
#print axioms PreparedEvaluationCut.ofSlots
#print axioms preparedRoomServices_restrict
#print axioms exists_reading_of_listedAppend
#print axioms PreparedFormationKeepsChartOn.formation
#print axioms preparedServedHistories_of_keepsChart
#print axioms preparedRawServedLists_of_keepsChart

end Hilbert16.CleanRoom.Route
