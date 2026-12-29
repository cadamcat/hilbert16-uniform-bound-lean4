import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.OrdinaryBox
import Hilbert16.CleanRoom.OrdinaryPull
import Hilbert16.CleanRoom.SolveFrozen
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

end Hilbert16.CleanRoom.Retention
