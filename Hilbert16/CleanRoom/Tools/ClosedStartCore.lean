import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
/-! # The visible start with a closed start at every paired operation

A start compares the new chart with the old one at the same stage, holds along
the admitted regimes, carries a front chart on which the first charts are
compared, and pairs the old operations with the new ones in their order. Quiet
operations stand in a front run or directly before an old adjustment or
restriction. Each pair is compared through a stage comparison which is itself
such a start. While the old chart is still a front run, so is the new one, the
first charts are compared on it, and its room projects into the old room.

A start has one of two strengths. A strict start also places its quiet
operations and keeps equal numbers of names at every pair; only the grouping
into changes reads these two facts. A weak start carries neither. Every strict
start is weak.
Source: `03-separation.tex:91–93`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:233–239,254–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The old operations in front of which the new calculation may hold quiet
operations. None of them stands after the first operation of a change. -/
def _root_.Hilbert16.CleanRoom.Instruction.Opens : Instruction → Prop
  | .adjust | .restrict _ | .select | .narrow .. => True
  | _ => False

/-- While the old chart is a front run, so is the new one, the two are
compared after it, and its room projects into the old room. A front run here
holds selections, product cuts and point corrections. -/
def FrontRoom {X D : Endpoint source} (p : Retention X D) : Prop :=
  (∀ i ∈ X.instructions, i.Front ∨ i = .adjust) → (∀ i ∈ D.instructions, i.Front ∨ i = .adjust) ∧
    p.FrontMatch ∧ MapsTo p.project D.field.core.realDomain X.field.core.realDomain

/-- Every dependent node which the comparison adds has a row in the inserted
ordinary block, read at a front chart of the new chart: its background there is
an analytic function of the inserted ordinary inputs alone, so it does not read
the fresh free inputs. Source: `05-elimination.tex:100–131,233–269`. -/
def FrontRows {X D : Endpoint source} (p : Retention X D) : Prop :=
  ∃ R : Endpoint source, R.FrontOf D ∧ D.n - X.n ≤ R.n ∧ ∀ i : Fin D.m, i ∉ range p.node →
    ∃ f : Space (D.n - X.n) → ℝ, AnalyticAt ℝ f 0 ∧ EndRow R (D.n - X.n) f i.val

/-- The start at one stage without its pairing: the comparison at the stage,
along the admitted regimes and on front runs, a front chart which carries
the comparison of the first charts and the inclusion of its room, and the rows
of the added dependent nodes at a front chart. -/
def FrontStage {X D : Endpoint source} (p : Retention X D) (s : ℕ → ℕ) : Prop :=
  p.SameStage s ∧ p.Passive ∧ p.MatchesAlongFree ∧ p.FrontRoom ∧
    (∃ (Q : Endpoint source) (g : Retention X.first Q), Q.FrontOf D ∧ g.FrontMatch ∧
      p.sameInsertion g ∧ MapsTo g.project Q.field.core.realDomain X.first.field.core.realDomain) ∧
    p.FrontRows

/-- An operation of a front run with stores: a selection, a product cut, a point
correction or a store. -/
def _root_.Hilbert16.CleanRoom.Instruction.FrontStored (i : Instruction) : Prop :=
  i.Front ∨ i = .adjust ∨ ∃ (count n' m' k' : ℕ) (f : PacketFormula count n' m' k'), i = .absorb f

/-- The front clause in which the new chart may hold stores while the old chart
is a front run. -/
def FrontRoomStored {X D : Endpoint source} (p : Retention X D) : Prop :=
  (∀ i ∈ X.instructions, i.Front ∨ i = .adjust) → (∀ i ∈ D.instructions, i.FrontStored) ∧
    p.FrontMatch ∧ MapsTo p.project D.field.core.realDomain X.field.core.realDomain

/-- A front chart with stores: an earlier chart reached by selections, product
cuts, point corrections and stores. -/
def _root_.Hilbert16.CleanRoom.Endpoint.FrontOfStored (Q I : Endpoint source) : Prop :=
  Q.Earlier I ∧ ∀ i ∈ Q.instructions, i.FrontStored

/-- An operation of a front run with the flag: down, a selection, a product cut
or a point correction; up, also a store. -/
def _root_.Hilbert16.CleanRoom.Instruction.FrontAt (stored : Bool) (i : Instruction) : Prop :=
  match stored with
  | false => i.Front ∨ i = .adjust
  | true => i.FrontStored

/-- A front chart with the flag: an earlier chart all of whose operations are
those of a front run with the flag. -/
def _root_.Hilbert16.CleanRoom.Endpoint.FrontOfAt (stored : Bool) (Q I : Endpoint source) : Prop :=
  Q.Earlier I ∧ ∀ i ∈ Q.instructions, i.FrontAt stored

/-- Whether the new charts of the closed starts read here may hold stores while
their old charts are front runs. Unless asked otherwise, they may not. -/
class StoreFlag where
  stored : Bool

/-- By default the new charts of a closed start hold no store while the old
charts are front runs. -/
instance (priority := low) StoreFlag.keep : StoreFlag := ⟨false⟩

/-- The rows of the added dependent nodes, read at a front chart with the flag. -/
def FrontRowsAt {X D : Endpoint source} (p : Retention X D) (stored : Bool) : Prop :=
  ∃ R : Endpoint source, R.FrontOfAt stored D ∧ D.n - X.n ≤ R.n ∧ ∀ i : Fin D.m, i ∉ range p.node →
    ∃ f : Space (D.n - X.n) → ℝ, AnalyticAt ℝ f 0 ∧ EndRow R (D.n - X.n) f i.val

/-- The start at one stage with stores on the new chart: as `FrontStage`, with
the front clause, the front chart and the rows allowing stores. A start of this
kind stands only as the second factor of a composition. -/
def FrontStageStored {X D : Endpoint source} (p : Retention X D) (s : ℕ → ℕ) : Prop :=
  p.SameStage s ∧ p.Passive ∧ p.MatchesAlongFree ∧ p.FrontRoomStored ∧
    (∃ (Q : Endpoint source) (g : Retention X.first Q), Q.FrontOfStored D ∧ g.FrontMatch ∧
      p.sameInsertion g ∧ MapsTo g.project Q.field.core.realDomain X.first.field.core.realDomain) ∧
    p.FrontRowsAt true

/-- The front clause with the flag: down, `FrontRoom`; up, `FrontRoomStored`. -/
def FrontRoomAt {X D : Endpoint source} (p : Retention X D) (stored : Bool) : Prop :=
  match stored with
  | false => p.FrontRoom
  | true => p.FrontRoomStored

/-- The start at one stage with the flag: down, `FrontStage`; up, `FrontStageStored`. -/
def FrontStageAt {X D : Endpoint source} (p : Retention X D) (stored : Bool) (s : ℕ → ℕ) : Prop :=
  match stored with
  | false => p.FrontStage s
  | true => p.FrontStageStored s

/-- An operation of a front run is one with either flag. -/
theorem _root_.Hilbert16.CleanRoom.Instruction.frontAt_of_front {w : Bool} {i : Instruction}
    (h : i.Front ∨ i = .adjust) : i.FrontAt w := by
  cases w
  · exact h
  · rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- The front clause with the flag, from its formula. -/
theorem FrontRoomAt.intro {w : Bool} {X D : Endpoint source} {p : Retention X D}
    (h : (∀ i ∈ X.instructions, i.Front ∨ i = .adjust) → (∀ i ∈ D.instructions, i.FrontAt w) ∧
      p.FrontMatch ∧ MapsTo p.project D.field.core.realDomain X.field.core.realDomain) :
    p.FrontRoomAt w := by
  cases w <;> exact h

/-- The front clause with the flag, read on a front run of the old chart. -/
theorem FrontRoomAt.apply {w : Bool} {X D : Endpoint source} {p : Retention X D} (h : p.FrontRoomAt w)
    (all : ∀ i ∈ X.instructions, i.Front ∨ i = .adjust) :
    (∀ i ∈ D.instructions, i.FrontAt w) ∧ p.FrontMatch ∧
      MapsTo p.project D.field.core.realDomain X.field.core.realDomain := by
  cases w <;> exact h all

/-- The start at one stage with the flag, as one formula. -/
theorem FrontStageAt.unfold {w : Bool} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (h : p.FrontStageAt w s) :
    p.SameStage s ∧ p.Passive ∧ p.MatchesAlongFree ∧ p.FrontRoomAt w ∧
      (∃ (Q : Endpoint source) (g : Retention X.first Q), Q.FrontOfAt w D ∧ g.FrontMatch ∧
        p.sameInsertion g ∧ MapsTo g.project Q.field.core.realDomain X.first.field.core.realDomain) ∧
      p.FrontRowsAt w := by
  cases w <;> exact h

/-- The start at one stage with the flag, from its formula. -/
theorem FrontStageAt.fold {w : Bool} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (h : p.SameStage s ∧ p.Passive ∧ p.MatchesAlongFree ∧ p.FrontRoomAt w ∧
      (∃ (Q : Endpoint source) (g : Retention X.first Q), Q.FrontOfAt w D ∧ g.FrontMatch ∧
        p.sameInsertion g ∧ MapsTo g.project Q.field.core.realDomain X.first.field.core.realDomain) ∧
      p.FrontRowsAt w) :
    p.FrontStageAt w s := by
  cases w <;> exact h

/-- The front clause of a start with the flag. -/
theorem FrontStageAt.frontRoom {w : Bool} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (h : p.FrontStageAt w s) : p.FrontRoomAt w :=
  h.unfold.2.2.2.1

theorem FrontStageAt.sameStage {w : Bool} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (h : p.FrontStageAt w s) : p.SameStage s :=
  h.unfold.1

theorem FrontStageAt.passive {w : Bool} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (h : p.FrontStageAt w s) : p.Passive :=
  h.unfold.2.1

theorem FrontStageAt.matchesAlongFree {w : Bool} {X D : Endpoint source} {p : Retention X D}
    {s : ℕ → ℕ} (h : p.FrontStageAt w s) : p.MatchesAlongFree :=
  h.unfold.2.2.1

/-- The front chart of a start with the flag. -/
theorem FrontStageAt.frontChart {w : Bool} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (h : p.FrontStageAt w s) :
    ∃ (Q : Endpoint source) (g : Retention X.first Q), Q.FrontOfAt w D ∧ g.FrontMatch ∧
      p.sameInsertion g ∧ MapsTo g.project Q.field.core.realDomain X.first.field.core.realDomain :=
  h.unfold.2.2.2.2.1

theorem FrontStageAt.rows {w : Bool} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (h : p.FrontStageAt w s) : p.FrontRowsAt w :=
  h.unfold.2.2.2.2.2

/-- A start with the flag down is a start with either flag. -/
theorem FrontStage.flag {w : Bool} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    (h : p.FrontStage s) : p.FrontStageAt w s := by
  obtain ⟨stage, pass, along, room, ⟨Q, g, ⟨hQ, frontQ⟩, fm, ins, maps⟩, ⟨R, ⟨hR, frontR⟩, bound, rows⟩⟩ := h
  refine FrontStageAt.fold ⟨stage, pass, along, FrontRoomAt.intro fun all => ?_,
    ⟨Q, g, ⟨hQ, fun i hi => Instruction.frontAt_of_front (frontQ i hi)⟩, fm, ins, maps⟩,
    ⟨R, ⟨hR, fun i hi => Instruction.frontAt_of_front (frontR i hi)⟩, bound, rows⟩⟩
  obtain ⟨front, m, mp⟩ := room all
  exact ⟨fun i hi => Instruction.frontAt_of_front (front i hi), m, mp⟩

/-- Values of two order embeddings which are equal up to their index types. -/
theorem node_val_of_heq' {a b a' b' : ℕ} {f : Fin a ↪o Fin b} {g : Fin a' ↪o Fin b'}
    (ha : a' = a) (hb : b' = b) (h : HEq f g) (j : Fin a) :
    (g (Fin.cast ha.symm j)).val = (f j).val := by
  subst ha hb
  obtain rfl := eq_of_heq h
  rfl

/-- The rows stay with a later comparison of the same insertion: the same front
chart is a front chart of the later new chart. -/
theorem FrontRows.advance {E D E' V : Endpoint source} {p : Retention E D} {out : Retention E' V}
    (rows : p.FrontRows) (past : E.Earlier E') (later : D.Earlier V) (ins : out.sameInsertion p) :
    out.FrontRows := by
  obtain ⟨R, ⟨RD, Rfront⟩, bound, all⟩ := rows
  obtain ⟨hmE, _⟩ := past.current
  obtain ⟨hmD, _⟩ := later.current
  have size : D.n - E.n = V.n - E'.n := ins.2.2.2
  refine ⟨R, ⟨RD.trans later, Rfront⟩, by omega, fun i hi => ?_⟩
  have hi' : Fin.cast hmD i ∉ range p.node := by
    rintro ⟨j, hj⟩
    apply hi
    refine ⟨Fin.cast hmE.symm j, Fin.ext ?_⟩
    rw [node_val_of_heq' hmE hmD ins.1 j, hj, Fin.coe_cast]
  obtain ⟨f, an, row⟩ := all _ hi'
  rw [← size]
  exact ⟨f, an, row⟩

/-- The rows with the flag stay with a later comparison of the same insertion. -/
theorem FrontRowsAt.advance {w : Bool} {E D E' V : Endpoint source} {p : Retention E D}
    {out : Retention E' V} (rows : p.FrontRowsAt w) (past : E.Earlier E') (later : D.Earlier V)
    (ins : out.sameInsertion p) : out.FrontRowsAt w := by
  obtain ⟨R, ⟨RD, Rfront⟩, bound, all⟩ := rows
  obtain ⟨hmE, _⟩ := past.current
  obtain ⟨hmD, _⟩ := later.current
  have size : D.n - E.n = V.n - E'.n := ins.2.2.2
  refine ⟨R, ⟨RD.trans later, Rfront⟩, by omega, fun i hi => ?_⟩
  have hi' : Fin.cast hmD i ∉ range p.node := by
    rintro ⟨j, hj⟩
    apply hi
    refine ⟨Fin.cast hmE.symm j, Fin.ext ?_⟩
    rw [node_val_of_heq' hmE hmD ins.1 j, hj, Fin.coe_cast]
  obtain ⟨f, an, row⟩ := all _ hi'
  rw [← size]
  exact ⟨f, an, row⟩

/-- A pair of cuts admits the points of the new chart whose retained free inputs
lie in the old cut: along every regime of the new chart, eventually, a point whose
retained free inputs are admitted to the old chart and lie in the old cut has its
free inputs in the new cut. Other pairs ask nothing. A point within a fixed
distance of a regime lies on a regime through such points, so the record holds
at every such point as well.
Source: `05-elimination.tex:110–115,139–143,624–626`. -/
def CutTube {E D : Endpoint source} (g : Retention E D) (i j : Instruction) : Prop :=
  ∀ (U : Set (Space E.n)) (W : Set (Space E.k)) (U' : Set (Space D.n)) (W' : Set (Space D.k)),
    i = .narrow U W → j = .narrow U' W' →
    ∀ V : PacketRegimeWitness D.field.core, ∀ᶠ a in atTop, g.FreeAdmitted (V.point a) →
      E.field.freeInput (g.project (V.point a)) ∈ W → D.field.freeInput (V.point a) ∈ W'

/-- A pair which is not a pair of cuts admits trivially. -/
theorem CutTube.of_not_narrow {E D : Endpoint source} {g : Retention E D} {i j : Instruction}
    (h : ∀ (U : Set (Space E.n)) (W : Set (Space E.k)), i = .narrow U W → False) : g.CutTube i j :=
  fun U W _ _ hi => (h U W hi).elim

/-- A move is not a cut. -/
theorem CutTube.of_move {E D : Endpoint source} {g : Retention E D} {a d : ℕ} {u : Space a} {v : Space d}
    (move : Move u v) (j : Instruction) : g.CutTube move.instruction j :=
  .of_not_narrow fun _ _ h => by cases move <;> cases h

/-- The retained free inputs of a point are its free inputs at the retained positions. -/
theorem freeInput_project {E D : Endpoint source} (g : Retention E D) (x : Space (D.n+D.k)) :
    E.field.freeInput (g.project x) = fun l => D.field.freeInput x (g.free l) := by
  funext l
  simp [Retention.project, RealPacketField.freeInput]

/-- A new cut which holds, in the free room of its chart, every point whose retained
free inputs lie in the old cut admits. -/
theorem CutTube.of_pointwise {E D : Endpoint source} {g : Retention E D} {i j : Instruction}
    (h : ∀ (U : Set (Space E.n)) (W : Set (Space E.k)) (U' : Set (Space D.n)) (W' : Set (Space D.k)),
      i = .narrow U W → j = .narrow U' W' →
      ∀ v ∈ D.field.core.freeDomain, (fun l => v (g.free l)) ∈ W → v ∈ W') : g.CutTube i j := by
  intro U W U' W' hi hj V
  refine Eventually.of_forall fun a _ ret => h U W U' W' hi hj (D.field.freeInput (V.point a))
    ((D.field.core.real_domain_product _).mp (V.admissible a)).2 ?_
  rwa [freeInput_project] at ret

/-- A new cut which holds the retained preimage of the old one in its free room admits. -/
theorem CutTube.of_preimage {E D : Endpoint source} {g : Retention E D}
    {U : Set (Space E.n)} {W : Set (Space E.k)} {U' : Set (Space D.n)} {W' : Set (Space D.k)}
    (h : ∀ v ∈ D.field.core.freeDomain, (fun l => v (g.free l)) ∈ W → v ∈ W') :
    g.CutTube (.narrow U W) (.narrow U' W') :=
  CutTube.of_pointwise fun _ _ _ _ hi hj => by
    cases hi
    cases hj
    exact h

/-- One paired operation, compared through the given stage comparison. -/
def StepVia {X D : Endpoint source} (p : Retention X D) (sub : ℕ → ℕ) (old : Position source (X.n+X.k))
    (new : Position source (D.n+D.k)) (g : Retention old.before new.before) (s : ℕ → ℕ) : Prop :=
  g.SameStage s ∧ p.sameInsertion g ∧ g.step old.instruction new.instruction ∧
    (∀ i : Fin (old.before.d+1), ∃ j : Fin (X.d+1), j.val=i.val ∧ (p.slot j).val=(g.slot i).val) ∧
    (match old.instruction with
     | .absorb _ => ∃ j : Fin (X.d+1), j.val=old.before.d+1 ∧ (p.slot j).val=new.before.d+1
     | _ => True) ∧
    (∀ᶠ a in atTop, s (new.index a) = old.index (sub a)) ∧
    p.AlongFree (fun x => g.project (new.input x) = old.input (p.project x)) ∧
    g.CutTube old.instruction new.instruction

/-- A paired operation without the record of its cut: the body of an embedded step. -/
def StepBody {X D : Endpoint source} (p : Retention X D) (sub : ℕ → ℕ) (old : Position source (X.n+X.k))
    (new : Position source (D.n+D.k)) (g : Retention old.before new.before) (s : ℕ → ℕ) : Prop :=
  g.SameStage s ∧ p.sameInsertion g ∧ g.step old.instruction new.instruction ∧
    (∀ i : Fin (old.before.d+1), ∃ j : Fin (X.d+1), j.val=i.val ∧ (p.slot j).val=(g.slot i).val) ∧
    (match old.instruction with
     | .absorb _ => ∃ j : Fin (X.d+1), j.val=old.before.d+1 ∧ (p.slot j).val=new.before.d+1
     | _ => True) ∧
    (∀ᶠ a in atTop, s (new.index a) = old.index (sub a)) ∧
    p.AlongFree (fun x => g.project (new.input x) = old.input (p.project x))

/-- A paired operation is an embedded step. -/
theorem StepVia.embedded {X D : Endpoint source} {p : Retention X D} {sub : ℕ → ℕ}
    {old : Position source (X.n+X.k)} {new : Position source (D.n+D.k)}
    {g : Retention old.before new.before} {s : ℕ → ℕ} (h : p.StepVia sub old new g s) :
    p.EmbeddedFreeStep sub old new := by
  obtain ⟨same, ins, step, slots, store, clock, maps, _⟩ := h
  exact ⟨g, s, same, ins, step, slots, store, clock, maps⟩

/-- A quiet cut keeps the points admitted to a first chart. For a cut it names a
chart `M` and a comparison of the first chart of `M` with the chart before the
cut, whose projected anchors approach the anchors of that first chart on a
clock, with equal original free inputs; along every regime of the chart before
the cut, eventually, a point whose retained free inputs lie in the room of that
first chart has its free inputs in the cut. Other quiet operations ask nothing.
A cut to the preimage of the room of a first chart is one; the record of a later
comparison composes with a paired cut.
Source: `04-calculus.tex:1121–1125`, `05-elimination.tex:96–98,110–115,624–626`. -/
def _root_.Hilbert16.CleanRoom.QuietCut {N : ℕ} (y : Position source N) : Prop :=
  ∀ (U : Set (Space y.before.n)) (W : Set (Space y.before.k)), y.instruction = .narrow U W →
    ∃ (M : Endpoint source) (g : Retention M.first y.before) (t : ℕ → ℕ), StrictMono t ∧
      Tendsto (fun a => M.first.field.freeInput (g.project (y.before.anchors.point a)) -
        M.first.field.freeInput (M.first.anchors.point (t a))) atTop (𝓝 0) ∧
      (∀ᶠ a in atTop, ∀ i, M.first.field.freeInput (g.project (y.before.anchors.point a)) (M.first.oldFree i) =
        M.first.field.freeInput (M.first.anchors.point (t a)) (M.first.oldFree i)) ∧
      ∀ V : PacketRegimeWitness y.before.field.core, ∀ᶠ a in atTop, g.FreeAdmitted (V.point a) →
        y.before.field.freeInput (V.point a) ∈ W

/-- An operation which is not a cut records nothing. -/
theorem _root_.Hilbert16.CleanRoom.QuietCut.of_not_narrow {N : ℕ} {y : Position source N}
    (h : ∀ (U : Set (Space y.before.n)) (W : Set (Space y.before.k)), y.instruction = .narrow U W → False) :
    QuietCut y :=
  fun U W hy => (h U W hy).elim

/-- A selection records nothing. -/
theorem _root_.Hilbert16.CleanRoom.QuietCut.of_select {N : ℕ} {y : Position source N}
    (h : y.instruction = .select) : QuietCut y :=
  .of_not_narrow fun _ _ hy => by rw [h] at hy; cases hy

/-- A store records nothing. -/
theorem _root_.Hilbert16.CleanRoom.QuietCut.of_absorb {N : ℕ} {y : Position source N}
    {d n m k : ℕ} {f : PacketFormula d n m k} (h : y.instruction = .absorb f) : QuietCut y :=
  .of_not_narrow fun _ _ hy => by rw [h] at hy; cases hy

/-- A cut which holds, in the free room of the chart before it, every point whose
free inputs retained by a first chart lie in its room, on a comparison whose
projected anchors hit those of the first chart, records it. -/
theorem _root_.Hilbert16.CleanRoom.QuietCut.of_preimage {N : ℕ} {y : Position source N}
    {M : Endpoint source} (g : Retention M.first y.before) {t : ℕ → ℕ} (ht : StrictMono t)
    (hits : ∀ᶠ a in atTop, g.project (y.before.anchors.point a) = M.first.anchors.point (t a))
    (keeps : ∀ (U : Set (Space y.before.n)) (W : Set (Space y.before.k)), y.instruction = .narrow U W →
      ∀ v ∈ y.before.field.core.freeDomain, (fun l => v (g.free l)) ∈ M.first.field.core.freeDomain → v ∈ W) :
    QuietCut y := by
  intro U W hy
  refine ⟨M, g, t, ht, ?_, ?_, fun V => Eventually.of_forall fun a adm => ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hits] with a ha
    rw [ha, sub_self]
  · filter_upwards [hits] with a ha
    intro i
    rw [ha]
  · refine keeps U W hy _ ((y.before.field.core.real_domain_product _).mp (V.admissible a)).2 ?_
    unfold FreeAdmitted at adm
    rw [freeInput_project] at adm
    exact adm

mutual
/-- A start whose pairing carries, at every pair, a start of the same kind and
strength. The new charts may hold stores in a front run of the old ones only
when the flag is up. -/
inductive Closed [flag : StoreFlag] : {X D : Endpoint source} → Retention X D → (ℕ → ℕ) → (strict : Bool := true) → Prop
  | unchanged (X : Endpoint source) {strict : Bool} : Closed (Retention.identity X) id strict
  | stage {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool}
      (here : p.FrontStageAt flag.stored s)
      (pairs : ClosedPairs p s true true X.path D.path strict) : Closed p s strict

/-- The old operations paired with the new ones in their order, each pair
through a closed stage comparison of the same strength. When strict, the two
charts before each pair hold equal numbers of names, and quiet operations stand
in the front run, which ends at the first pair, after the last pair when the
second flag allows it, or directly before an old operation which opens; a
quiet cut stands only in the front run or directly before an old operation which
opens and is not a selection. -/
inductive ClosedPairs [flag : StoreFlag] : {X D : Endpoint source} → Retention X D → (ℕ → ℕ) → Bool → Bool →
    List (Position source (X.n+X.k)) → List (Position source (D.n+D.k)) → (strict : Bool := true) → Prop
  | nil {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {front last strict : Bool} :
      ClosedPairs p s front last [] [] strict
  | pair {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {front last strict : Bool}
      {x : Position source (X.n+X.k)} {y : Position source (D.n+D.k)}
      {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))}
      (g : Retention x.before y.before) (t : ℕ → ℕ) (closed : Closed g t strict)
      (room : g.FrontRoomAt flag.stored)
      (old : x.before.Earlier X) (new : y.before.Earlier D)
      (step : p.StepVia s x y g t) (names : strict = true → x.before.d = y.before.d)
      (rest : ClosedPairs p s false last xs ys strict) :
      ClosedPairs p s front last (x :: xs) (y :: ys) strict
  | quiet {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {front last strict : Bool}
      {y : Position source (D.n+D.k)}
      {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))}
      {cutRecord : QuietCut y}
      {cutPlaced : y.instruction.Front → y.instruction ≠ .select → strict = true →
        front = true ∨ ∃ x xs', xs = x :: xs' ∧ x.instruction.Opens ∧ x.instruction ≠ .select}
      (extra : p.quietWithNames y.instruction)
      (placed : strict = true →
        front = true ∨ (last = true ∧ xs = []) ∨ ∃ x xs', xs = x :: xs' ∧ x.instruction.Opens)
      (rest : ClosedPairs p s front last xs ys strict) :
      ClosedPairs p s front last xs (y :: ys) strict
  | frontAdjust {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {last strict : Bool}
      {y : Position source (D.n+D.k)}
      {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))}
      (correction : y.instruction = .adjust)
      (rest : ClosedPairs p s true last xs ys strict) :
      ClosedPairs p s true last xs (y :: ys) strict
end

/-- Every quiet operation of the new path writes no name: it is a selection or
a cut. -/
def NoQuietStores {X D : Endpoint source} (p : Retention X D) : Prop :=
  ∀ y ∈ D.path, p.quietWithNames y.instruction → y.instruction.writesSlot = none

/-- A closed pairing is a pairing. -/
theorem ClosedPairs.forget {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {front last strict : Bool}
    {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))} :
    ClosedPairs p s front last xs ys strict →
      PairedPaths (p.EmbeddedFreeStep s)
        (fun new => p.quietWithNames new.instruction ∨ new.instruction = .adjust) xs ys
  | .nil => .nil
  | .pair _ _ _ _ _ _ step _ rest => .pair step.embedded rest.forget
  | .quiet extra _ rest => .quiet (.inl extra) rest.forget
  | .frontAdjust correction rest => .quiet (.inr correction) rest.forget

/-- A closed pairing of the whole paths of the two charts. -/
abbrev ClosedFull [flag : StoreFlag] {X D : Endpoint source} (p : Retention X D) (s : ℕ → ℕ) (front last : Bool)
    (strict : Bool := true) : Prop :=
  ClosedPairs p s front last X.path D.path strict

#print axioms CutTube.of_move
#print axioms CutTube.of_pointwise
#print axioms CutTube.of_preimage
#print axioms StepVia.embedded
#print axioms QuietCut.of_preimage
#print axioms ClosedPairs.forget
#print axioms FrontRowsAt.advance
#print axioms Instruction.frontAt_of_front
#print axioms FrontRoomAt.intro
#print axioms FrontRoomAt.apply
#print axioms FrontStageAt.unfold
#print axioms FrontStageAt.fold
#print axioms FrontStageAt.frontRoom
#print axioms FrontStage.flag
#print axioms FrontStageAt.sameStage
#print axioms FrontStageAt.passive
#print axioms FrontStageAt.matchesAlongFree
#print axioms FrontStageAt.frontChart
#print axioms FrontStageAt.rows

end Hilbert16.CleanRoom.Retention
