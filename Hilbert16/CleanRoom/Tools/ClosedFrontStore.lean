import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.RetestStoredSeries
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedSteps
import Hilbert16.CleanRoom.Tools.ClosedStore
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.WrittenSlot
/-! # Extending a closed pairing with quiet cuts in front by a matched store

The earlier pairs and quiet operations are read on the stored charts in place,
and the matched store is paired after them through the previous comparison.
Source: `04-calculus.tex:223–241,1107–1137`, `05-elimination.tex:254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
open private Hilbert16.CleanRoom.Retention.storeBoth from Hilbert16.CleanRoom.Calculus.RetestStoredSeries
open private Hilbert16.CleanRoom.Retention.newOnset from Hilbert16.CleanRoom.Calculus.RetestStoredSeries
open private Hilbert16.CleanRoom.Retention.storeBoth_slot_cast from Hilbert16.CleanRoom.Calculus.RetestStoredSeries
open private Hilbert16.CleanRoom.Retention.storeBoth_slot_last from Hilbert16.CleanRoom.Calculus.RetestStoredSeries

/-- A closed pairing with quiet cuts in front of the whole paths of the two charts. -/
abbrev ClosedFullFront [flag : StoreFlag] {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
    {X D : Endpoint source} (p : Retention X D) (s : ℕ → ℕ) (front last : Bool)
    (strict : Bool := true) : Prop :=
  ClosedPairsFront p s front last X.path D.path strict

/-- A closed pairing with quiet cuts in front read through later maps, every
pair keeping its stage comparison, where the transfer may use that the
operations lie on given lists. -/
theorem ClosedPairsFront.reread_mem {flag : StoreFlag} {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
    {X D U V : Endpoint source} {p : Retention X D} {out : Retention U V}
    {sub s : ℕ → ℕ} {front last strict : Bool}
    (fo : Space (U.n+U.k) → Space (X.n+X.k)) (so : ℕ → ℕ)
    (fn : Space (V.n+V.k) → Space (D.n+D.k)) (sn : ℕ → ℕ)
    {xs₀ : List (Position source (X.n+X.k))} {ys₀ : List (Position source (D.n+D.k))}
    (step : ∀ x ∈ xs₀, ∀ y ∈ ys₀, ∀ (g : Retention x.before y.before) (t : ℕ → ℕ),
      p.StepVia sub x y g t → out.StepVia s (readThrough fo so x) (readThrough fn sn y) g t)
    (quiet : ∀ y ∈ ys₀, p.quietWithNames y.instruction → out.quietWithNames y.instruction)
    (old : X.Earlier U) (new : D.Earlier V) :
    ∀ {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    xs ⊆ xs₀ → ys ⊆ ys₀ → ClosedPairsFront p sub front last xs ys strict →
      ClosedPairsFront out s front last (xs.map (readThrough fo so)) (ys.map (readThrough fn sn)) strict
  | _, _, _, _, .nil => .nil
  | _, _, hx, hy, .pair g t c r o n st nm rest =>
    .pair g t c r (o.trans old) (n.trans new)
      (step _ (hx (List.mem_cons_self ..)) _ (hy (List.mem_cons_self ..)) g t st) nm
      (ClosedPairsFront.reread_mem fo so fn sn step quiet old new
        (fun _ hz => hx (List.mem_cons_of_mem _ hz)) (fun _ hz => hy (List.mem_cons_of_mem _ hz)) rest)
  | _, _, hx, hy, .quiet (cutRecord := qr) e placed inF rest =>
    .quiet (cutRecord := qr) (quiet _ (hy (List.mem_cons_self ..)) e)
      (fun hs => match placed hs with
       | .inl h => .inl h
       | .inr (.inl ⟨h, eq⟩) => .inr (.inl ⟨h, by rw [eq]; rfl⟩)
       | .inr (.inr ⟨x, xs', eq, op⟩) => .inr (.inr ⟨readThrough fo so x, xs'.map (readThrough fo so),
          by rw [eq]; rfl, op⟩))
      inF
      (ClosedPairsFront.reread_mem fo so fn sn step quiet old new hx
        (fun _ hz => hy (List.mem_cons_of_mem _ hz)) rest)
  | _, _, hx, hy, .frontAdjust c rest =>
    .frontAdjust c
      (ClosedPairsFront.reread_mem fo so fn sn step quiet old new hx
        (fun _ hz => hy (List.mem_cons_of_mem _ hz)) rest)

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D) {sub : ℕ → ℕ}
  (f : PacketFormula (E.d + 1) E.n E.m E.k)
  (admitted : Stage.wellFormed E.slots E.anchors f)
  (old : (E.history.packet f).isSome) (pos : ((E.history.packet f).get old).Positive)
  (store : Stage.canStore E.slots E.anchors f old)
  (new : (D.history.packet (p.raise f)).isSome)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A closed pairing with quiet cuts in front extended by a matched store, the
new pair compared through the previous comparison. -/
theorem ClosedPairsFront.storeBoth {flag : StoreFlag} (same : p.SameStage sub) (passive : p.Passive) {front strict : Bool}
    (pairs : ClosedPairsFront p sub front false E.path D.path strict) (closed : p.ClosedFront sub strict)
    (room : p.FrontRoomAt flag.stored) (stores : strict = true → E.d = D.d) {tail : ℕ → ℕ}
    (clock : ∀ᶠ a in atTop, sub (a + p.newOnset same f old pos new) =
      tail a + (Stage.store_tail E.slots E.anchors f old E.history.ready store).choose) :
    (p.storeBoth same f admitted old pos store new).ClosedFullFront tail front false strict ∧
      (strict = true → (E.history.absorb f admitted old pos store).endpoint.d =
        (D.history.absorb (p.raise f) (same.admissible f admitted) new
          (same.retested_positive f old pos new).1 (same.retested_positive f old pos new).2.1).endpoint.d) := by
  let out := p.storeBoth same f admitted old pos store new
  let restriction := Stage.store_restriction E.slots E.anchors f old E.history.ready store
  let e : ℕ → ℕ := fun a => a + (Stage.store_tail E.slots E.anchors f old E.history.ready store).choose
  let d : ℕ → ℕ := fun a => a + p.newOnset same f old pos new
  have late : Tendsto d atTop atTop :=
    (show StrictMono d from fun _ _ h => Nat.add_lt_add_right h _).tendsto_atTop
  have castVal (i : Fin (E.d+1)) : (out.slot i.castSucc).val = (p.slot i).val :=
    congrArg Fin.val (p.storeBoth_slot_cast same f admitted old pos store new i)
  have lastVal : (out.slot (Fin.last (E.d+1))).val = D.d+1 :=
    congrArg Fin.val (p.storeBoth_slot_last same f admitted old pos store new)
  let built := same.retested_positive f old pos new
  let Y := (D.history.absorb (p.raise f) (same.admissible f admitted) new built.1 built.2.1).endpoint
  have actual : Y.path = Position.append D D.path (.absorb (p.raise f)) id d := by cases D; rfl
  obtain ⟨toY,input,_⟩ := Endpoint.at_last_step actual
  let oldStep := fun x : Position source (E.n + E.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ e⟩ : Position source (E.n + E.k))
  let newStep := fun x : Position source (D.n + D.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ d⟩ : Position source (D.n + D.k))
  have actualOld : (E.history.absorb f admitted old pos store).endpoint.path =
      Position.append E E.path (.absorb f) id e := by cases E; rfl
  obtain ⟨toE,_,_⟩ := Endpoint.at_last_step actualOld
  have stepT : ∀ I ∈ E.path, ∀ J ∈ D.path, ∀ (g : Retention I.before J.before) (seq : ℕ → ℕ),
      p.StepVia sub I J g seq → out.StepVia tail (readThrough id e I) (readThrough id d J) g seq := by
    intro I _ J _ g seq receipt
    obtain ⟨stage,insert,step,slots,name,indices,maps,cut⟩ := receipt
    refine ⟨stage,insert,step,?_,?_,?_,?_,cut⟩
    · intro i
      obtain ⟨j,eq,val⟩ := slots i
      exact ⟨j.castSucc,eq,(castVal j).trans val⟩
    · cases action : I.instruction with
      | absorb expression =>
        simp only [action] at name
        obtain ⟨j,eq,val⟩ := name
        exact ⟨j.castSucc,eq,(castVal j).trans val⟩
      | affine => trivial
      | passive => trivial
      | restrict => trivial
      | solve => trivial
      | narrow => trivial
      | select => trivial
      | adjust => trivial
    · filter_upwards [late.eventually indices,clock] with a align sameClock
      change sub (d a) = e (tail a) at sameClock
      change seq (J.index (d a)) = I.index (e (tail a))
      rw [← sameClock]
      exact align
    · intro B
      have pull := maps.on_earlier toY B
      rw [input] at pull
      filter_upwards [pull,out.project_admitted_free B] with a compare inside free
      have oldInside : p.project (B.point a) ∈ E.field.core.realDomain :=
        restriction.real_subset (inside free)
      have oldFree : p.FreeAdmitted (B.point a) :=
        ((E.field.core.real_domain_product _).mp oldInside).2
      exact compare oldFree

  have quietT : ∀ J ∈ D.path, p.quietWithNames J.instruction → out.quietWithNames J.instruction := by
    intro J hj quietReceipt
    refine ⟨quietReceipt.1,?_⟩
    cases action : J.instruction with
    | @absorb count n m k expression =>
      have fresh : count ∉ range (fun i => (p.slot i).val) := by
        simpa [action] using quietReceipt.2
      rintro ⟨i,eq⟩
      change Fin (E.d+1+1) at i
      induction i using Fin.lastCases with
      | cast i => exact fresh ⟨i,(castVal i).symm.trans eq⟩
      | last =>
        have wrote : J.instruction.writesSlot = some count := by rw [action]; rfl
        obtain ⟨own,next,_⟩ := D.write_at_position J hj count wrote
        have bound := (D.atStep_earlier (J.before.path.length+1)).d_le
        rw [next,← own] at bound
        have equality := lastVal.symm.trans eq
        omega
    | affine => trivial
    | passive => trivial
    | restrict => trivial
    | solve => trivial
    | narrow => trivial
    | select => trivial
    | adjust => trivial

  have lastStep : out.StepVia tail ⟨E,.absorb f,id,e⟩ ⟨D,.absorb (p.raise f),id,d⟩ p sub := by
    refine ⟨same,⟨HEq.rfl,HEq.rfl,passive,rfl⟩,Or.inl ⟨f,rfl,rfl⟩,
      ?_,?_,clock,fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl,
      .of_not_narrow fun _ _ h => by cases h⟩
    · intro i
      exact ⟨i.castSucc,rfl,castVal i⟩
    · exact ⟨Fin.last (E.d+1),rfl,lastVal⟩


  refine ⟨?_, fun hs => d_step actualOld actual (g := p) (Or.inl ⟨f, rfl, rfl⟩) (stores hs)⟩
  unfold ClosedFullFront
  change ClosedPairsFront out tail front false (E.path.map (readThrough id e) ++ [⟨E,.absorb f,id,e⟩])
    (D.path.map (readThrough id d) ++ [⟨D,.absorb (p.raise f),id,d⟩]) strict
  have lastPair : ClosedPairsFront out tail false false [⟨E,.absorb f,id,e⟩] [⟨D,.absorb (p.raise f),id,d⟩]
      strict := by
    refine ClosedPairsFront.pair p sub closed room ?_ ?_ ?_ stores .nil
    · exact toE
    · exact toY
    · exact lastStep
  exact (pairs.reread_mem (p := p) (out := out) (s := tail) id e id d stepT quietT toE toY
    (fun _ h => h) (fun _ h => h)).append
    lastPair (fun h => Bool.noConfusion h)

#print axioms ClosedPairsFront.reread_mem
#print axioms ClosedPairsFront.storeBoth

end Hilbert16.CleanRoom.Retention
