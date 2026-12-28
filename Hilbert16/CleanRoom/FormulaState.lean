import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The retained product of a formula calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The current product and regime read from a calculation history. -/
private abbrev StageData (Tag : Type) (F : FlagSignature m k) (b : Space n) (d count : ℕ) :=
  Σ fields : Fin (count + 1) → RealPacketField Tag F n b,
    (Fin (d + 1) → Fin (count + 1)) × PacketRegimeWitness (fields 0).core

private abbrev StageData.cores {count : ℕ} (X : StageData Tag F b d count)
    (i : Fin (count + 1)) := (X.1 i).core

private theorem recut_recut {C : PacketCore Tag F n b} {U U' : Set (Space n)} {V V' : Set (Space k)}
    (h : Inside C U V) (h' : Inside (recut C U V h) U' V') (h₀ : Inside C U' V') :
    recut (recut C U V h) U' V' h' = recut C U' V' h₀ := rfl

private theorem regime_cast_point {C D : PacketCore Tag F n b} (same : C = D)
    (A : PacketRegimeWitness C) (i : ℕ) : (same ▸ A : PacketRegimeWitness D).point i = A.point i := by
  subst D
  rfl

private theorem context_on_output {C D : PacketCore Tag F n b} (output : PacketRestriction C D)
    (inside : Inside C D.ordinaryDomain D.freeDomain) :
    PacketRestriction C (recut C D.ordinaryDomain D.freeDomain inside) := by
  refine ⟨rfl, rfl, rfl, rfl, inside.2.2.2, fun R => ?_⟩
  obtain ⟨Q, hQ, enters⟩ := output.cofinal R
  exact ⟨Q, hQ, fun T => (enters T).mono fun _ ha => (D.real_domain_product _).mp ha⟩

private def appendedFields {count : ℕ} (X : StageData Tag F b d count)
    {v : Space (n + k) → ℝ} {spec : PacketCore Tag F n b → Prop} {Q : PacketCore Tag F n b}
    (done : Calculation.Done X.cores X.2.2 v spec Q) :
    Fin (count + 1 + 1) → RealPacketField Tag F n b :=
  Fin.snoc (fun i => recutField Q.ordinaryDomain Q.freeDomain (X.1 i) (done.2.1.choose i)
    (by simpa only [Fin.snoc_castSucc] using done.2.1.choose_spec.1.complex i.castSucc)) done.field

private theorem appendedCore {count : ℕ} (X : StageData Tag F b d count)
    {v : Space (n + k) → ℝ} {spec : PacketCore Tag F n b → Prop} {Q : PacketCore Tag F n b}
    (done : Calculation.Done X.cores X.2.2 v spec Q) (i : Fin (count + 1)) :
    (appendedFields X done i.castSucc).core =
      recut (X.cores i) Q.ordinaryDomain Q.freeDomain (done.2.1.choose i) := by
  simp only [appendedFields, Fin.snoc_castSucc, recutField]

private theorem entersAppended {count : ℕ} (X : StageData Tag F b d count)
    {v : Space (n + k) → ℝ} {spec : PacketCore Tag F n b → Prop} {Q : PacketCore Tag F n b}
    (done : Calculation.Done X.cores X.2.2 v spec Q) :
    ∃ N : ℕ, ∀ a, X.2.2.point (a + N) ∈
      (recut (X.cores 0) Q.ordinaryDomain Q.freeDomain (done.2.1.choose 0)).realDomain := by
  have enters := packetRestriction_eventually_mem_regime (context_on_output done.1 (done.2.1.choose 0))
    X.2.2 (PacketRequest.nonempty m n k b).some
  obtain ⟨N, hN⟩ := eventually_atTop.mp enters
  exact ⟨N, fun a => hN _ (Nat.le_add_left N a)⟩

private def appendStage {count : ℕ} (X : StageData Tag F b d count)
    {v : Space (n + k) → ℝ} {spec : PacketCore Tag F n b → Prop} {Q : PacketCore Tag F n b}
    (done : Calculation.Done X.cores X.2.2 v spec Q) : StageData Tag F b d (count + 1) :=
  ⟨appendedFields X done, Fin.castSucc ∘ X.2.1, (appendedCore X done 0).symm ▸
    packetRestriction_regime_tail (context_on_output done.1 (done.2.1.choose 0)) X.2.2
      (entersAppended X done).choose (entersAppended X done).choose_spec⟩

/-- The type of a history of each length, with its current product computed from its steps.
Each successor extends a shorter history by a completed operation on that history. -/
private def stateSchema (Tag : Type) (F : FlagSignature m k) (b : Space n) (d r : ℕ) :
    Σ H : Type 1, H → StageData Tag F b d (d + r) :=
  Nat.rec (motive := fun r => Σ H : Type 1, H → StageData Tag F b d (d + r))
    ⟨Σ Y : Fin (d + 1) → RealPacketField Tag F n b, PacketRegimeWitness (Y 0).core,
      fun ⟨Y, A⟩ => ⟨Y, id, A⟩⟩
    (fun _ previous =>
      ⟨Σ h : previous.1, Σ v : Space (n + k) → ℝ, Σ spec : PacketCore Tag F n b → Prop,
          {Q : PacketCore Tag F n b //
            Calculation.Done (previous.2 h).cores (previous.2 h).2.2 v spec Q},
        fun ⟨h, _, _, ⟨_, done⟩⟩ => appendStage (previous.2 h) done⟩)
    r

/-- The retained fields are obtained from the initial product by completed operations.
Source: `04-calculus.tex:223–241`. -/
structure CurrentState (Tag : Type) (F : FlagSignature m k) (b : Space n) (d : ℕ) where
  depth : ℕ
  private history : (stateSchema Tag F b d depth).1

namespace CurrentState

variable (S : CurrentState Tag F b d)

def initial (Y : Fin (d + 1) → RealPacketField Tag F n b) (A : PacketRegimeWitness (Y 0).core) :
    CurrentState Tag F b d := ⟨0, Y, A⟩

abbrev count := d + S.depth
private abbrev stage : StageData Tag F b d S.count := (stateSchema Tag F b d S.depth).2 S.history
abbrev field (i : Fin (S.count + 1)) := S.stage.1 i
abbrev original := S.stage.2.1
abbrev cores (i : Fin (S.count + 1)) := (S.field i).core
abbrev regime : PacketRegimeWitness (S.cores 0) := S.stage.2.2

private def extend {v : Space (n + k) → ℝ} {spec : PacketCore Tag F n b → Prop}
    {Q : PacketCore Tag F n b} (done : Calculation.Done S.cores S.regime v spec Q) :
    CurrentState Tag F b d :=
  ⟨S.depth + 1, S.history, v, spec, ⟨Q, done⟩⟩

/-- A change follows only completed operations of the calculation. -/
private inductive Trace : CurrentState Tag F b d → CurrentState Tag F b d → Type 1
  | same (S : CurrentState Tag F b d) : Trace S S
  | step (S : CurrentState Tag F b d) {v : Space (n + k) → ℝ} {spec : PacketCore Tag F n b → Prop}
      {Q : PacketCore Tag F n b} (done : Calculation.Done S.cores S.regime v spec Q) : Trace S (S.extend done)
  | join {S T U : CurrentState Tag F b d} : Trace S T → Trace T U → Trace S U

structure Change where
  next : CurrentState Tag F b d
  private trace : Trace S next

private structure Retention (T : CurrentState Tag F b d) where
  keep : Fin (S.count + 1) → Fin (T.count + 1)
  keep_zero : keep 0 = 0
  original : T.original = keep ∘ S.original
  context : PacketRestriction (S.cores 0) (T.cores 0)
  skipped : ℕ
  points : ∀ a, T.regime.point a = S.regime.point (a + skipped)
  retained : ∀ i {U V} (inside : Inside (T.cores (keep i)) U V),
    ∃ prior : Inside (S.cores i) U V,
      recut (T.cores (keep i)) U V inside = recut (S.cores i) U V prior
  value : ∀ i, (T.field (keep i)).value = (S.field i).value
  listed : JointGrowth.Recorded (S.cores 0) S.cores → JointGrowth.Recorded (T.cores 0) T.cores
  listedOn : ∀ (V : ServedChart (S.cores 0)) (near : Set (ComplexSpace n)) (order : ℕ),
    JointGrowth.ListedOn V near order S.cores → JointGrowth.ListedOn (V.restrict context) near order T.cores

private def Retention.same : Retention S S where
  keep := id
  keep_zero := rfl
  original := rfl
  context := ⟨rfl, rfl, rfl, rfl, Subset.rfl,
    fun R => ⟨R, R.refines_refl, fun T => Eventually.of_forall T.point_admissible⟩⟩
  skipped := 0
  points _ := rfl
  retained _ _ _ inside := ⟨inside, rfl⟩
  value _ := rfl
  listed := id
  listedOn _ _ _ h := h

private def Retention.join {T U : CurrentState Tag F b d} (left : Retention S T)
    (right : Retention T U) : Retention S U where
  keep := right.keep ∘ left.keep
  keep_zero := by simp only [Function.comp_apply, left.keep_zero, right.keep_zero]
  original := right.original.trans (congrArg (right.keep ∘ ·) left.original)
  context := packetRestriction_comp left.context right.context
  skipped := left.skipped + right.skipped
  points a := (right.points a).trans ((left.points (a + right.skipped)).trans
    (congrArg S.regime.point (by omega)))
  retained i _ _ inside := by
    obtain ⟨mid, eq⟩ := right.retained (left.keep i) inside
    obtain ⟨prior, eq'⟩ := left.retained i mid
    exact ⟨prior, eq.trans eq'⟩
  value i := (right.value (left.keep i)).trans (left.value i)
  listed := right.listed ∘ left.listed
  listedOn V near order h := right.listedOn (V.restrict left.context) near order (left.listedOn V near order h)

private def Retention.step {v : Space (n + k) → ℝ} {spec : PacketCore Tag F n b → Prop}
    {Q : PacketCore Tag F n b} (done : Calculation.Done S.cores S.regime v spec Q) :
    Retention S (S.extend done) := by
  let U := Q.ordinaryDomain
  let V := Q.freeDomain
  let inside := done.2.1.choose
  let fields := appendedFields S.stage done
  have kept (i : Fin (S.count + 1)) : (fields i.castSucc).core = recut (S.cores i) U V (inside i) :=
    appendedCore S.stage done i
  have context : (fields 0).core = recut (S.cores 0) U V (inside 0) := kept 0
  have restriction := context_on_output done.1 (inside 0)
  let tail := entersAppended S.stage done
  let N := tail.choose
  let A := packetRestriction_regime_tail restriction S.regime N tail.choose_spec
  have localRestriction : PacketRestriction (S.cores 0) (fields 0).core := by
    rw [context]
    exact restriction
  have all : (fun i => (fields i).core) =
      Fin.snoc (fun i => recut (S.cores i) U V (inside i)) Q := by
    funext i
    induction i using Fin.lastCases with
    | last => simp only [fields, appendedFields, Fin.snoc_last, Calculation.Done.field, realize]
    | cast i => simpa only [Fin.snoc_castSucc] using kept i
  refine ⟨Fin.castSucc, rfl, rfl, localRestriction, N, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact regime_cast_point context.symm A a
  · intro i U' V' future
    have mid : Inside (recut (S.cores i) U V (inside i)) U' V' := kept i ▸ future
    have prior : Inside (S.cores i) U' V' :=
      ⟨mid.1, mid.2.1, mid.2.2.1, mid.2.2.2.trans (inside i).2.2.2⟩
    exact ⟨prior, (recut_congr (kept i) future).trans (recut_recut (inside i) mid prior)⟩
  · intro i
    change (fields i.castSucc).value = (S.field i).value
    simp only [fields, appendedFields, Fin.snoc_castSucc, recutField]
  · intro _
    change JointGrowth.Recorded (fields 0).core (fun i => (fields i).core)
    rw [context, all]
    exact done.2.1.choose_spec.1
  · intro W near order h
    exact JointGrowth.ListedOn.congr_frame context.symm
      (W.restrict_heq context.symm restriction localRestriction) all.symm (done.2.1.choose_spec.2 W near order h)

private def Trace.retention : {S T : CurrentState Tag F b d} → Trace S T → Retention S T
  | _, _, .same S => Retention.same S
  | _, _, .step S done => Retention.step S done
  | _, _, .join left right => Retention.join _ left.retention right.retention

namespace Change

def same : S.Change := ⟨S, .same S⟩

def thenChange (left : S.Change) (right : left.next.Change) : S.Change :=
  ⟨right.next, .join left.trace right.trace⟩

variable {S} (change : S.Change)

abbrev keep := change.trace.retention.keep
abbrev keep_zero : change.keep 0 = 0 := change.trace.retention.keep_zero
abbrev original : change.next.original = change.keep ∘ S.original := change.trace.retention.original
abbrev context : PacketRestriction (S.cores 0) (change.next.cores 0) := change.trace.retention.context
abbrev skipped := change.trace.retention.skipped
abbrev points (a : ℕ) : change.next.regime.point a = S.regime.point (a + change.skipped) :=
  change.trace.retention.points a
abbrev retained (i : Fin (S.count + 1)) {U V} (inside : Inside (change.next.cores (change.keep i)) U V) :=
  change.trace.retention.retained i inside
abbrev value (i : Fin (S.count + 1)) : (change.next.field (change.keep i)).value = (S.field i).value :=
  change.trace.retention.value i
abbrev listed := change.trace.retention.listed
abbrev listedOn := change.trace.retention.listedOn

variable (S) in
theorem kept_tree (change : S.Change) (i : Fin (S.count + 1)) :
    (change.next.cores (change.keep i)).tree = (S.cores i).tree := by
  let C := change.next.cores (change.keep i)
  have room : Inside C C.ordinaryDomain C.freeDomain :=
    ⟨C.ordinaryDomain_open, C.ordinary_contains, C.freeDomain_open, fun x hx => (C.real_domain_product x).mpr hx⟩
  obtain ⟨_, same⟩ := change.retained i room
  have trees := congrArg (fun K : PacketCore Tag F n b => K.tree) same
  exact trees

end Change

/-- A successful expression reads an original slot or selects the last completed operation. -/
inductive Execution : CurrentState Tag F b d → Type 1
  | original (S : CurrentState Tag F b d) (i : Fin (d + 1)) : Execution S
  | completed {S : CurrentState Tag F b d} {v : Space (n + k) → ℝ}
      {spec : PacketCore Tag F n b → Prop} {Q : PacketCore Tag F n b}
      (done : Calculation.Done S.cores S.regime v spec Q) : Execution S
  | after {S : CurrentState Tag F b d} (before : S.Change)
      (out : Execution before.next) : Execution S

namespace Execution

variable {S}

def change : {S : CurrentState Tag F b d} → S.Execution → S.Change
  | S, .original _ _ => Change.same S
  | S, .completed done => ⟨S.extend done, .step S done⟩
  | S, .after before out => Change.thenChange S before out.change

def slot : {S : CurrentState Tag F b d} → (E : S.Execution) → Fin (E.change.next.count + 1)
  | S, .original _ i => S.original i
  | S, .completed _ => Fin.last (S.count + 1)
  | _, .after _ out => out.slot

end Execution

def Execution.result (E : S.Execution) := E.change.next.field E.slot

/-- A stored operand is read in its current room. -/
def lookup (i : Fin (d + 1)) : S.Execution := .original S i

/-- Append the real field computed by the completed operation on the current product. -/
def append {v : Space (n + k) → ℝ} {spec : PacketCore Tag F n b → Prop}
    (Q : PacketCore Tag F n b) (done : Calculation.Done S.cores S.regime v spec Q) : S.Execution :=
  .completed done

/-- The selected result of an append is the real field computed by that operation. -/
theorem append_result {v : Space (n + k) → ℝ} {spec : PacketCore Tag F n b → Prop}
    (Q : PacketCore Tag F n b) (done : Calculation.Done S.cores S.regime v spec Q) :
    (append S Q done).result S = done.field := by
  change appendedFields S.stage done (Fin.last (S.count + 1)) = done.field
  exact Fin.snoc_last _ _

/-- Every field in the new state has the room of the actual selected output. -/
theorem append_domains {v : Space (n + k) → ℝ} {spec : PacketCore Tag F n b → Prop}
    (Q : PacketCore Tag F n b) (done : Calculation.Done S.cores S.regime v spec Q)
    (i : Fin ((append S Q done).change.next.count + 1)) :
    ((append S Q done).change.next.cores i).ordinaryDomain = Q.ordinaryDomain ∧
      ((append S Q done).change.next.cores i).freeDomain = Q.freeDomain := by
  change Fin (S.count + 1 + 1) at i
  change (appendedFields S.stage done i).core.ordinaryDomain = Q.ordinaryDomain ∧
    (appendedFields S.stage done i).core.freeDomain = Q.freeDomain
  induction i using Fin.lastCases with
  | last => simp only [appendedFields, Fin.snoc_last, Calculation.Done.field, realize, and_self]
  | cast i => rw [appendedCore]; exact ⟨rfl, rfl⟩

#print axioms append
#print axioms append_domains

end CurrentState

end Hilbert16.CleanRoom.PacketFormula
