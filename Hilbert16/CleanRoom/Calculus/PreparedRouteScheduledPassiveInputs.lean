import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # Passive inputs at the initial chart of a graph calculation -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

def Instruction.FixesFirst (l : ℕ) : Instruction → Prop
  | .affine b c L => ∀ x i, i.val < l → affineOrdinaryMap b c L x i = x i
  | _ => True

namespace ScheduledPreparedRetention

variable {E D : ScheduledPreparedEndpoint source} {p : ScheduledPreparedRetention E D}

private theorem fixesFirst_of_step {l : ℕ} {i j : Instruction}
    (pass : p.Passive) (size : D.n - E.n = l) (h : p.step i j) :
    Instruction.FixesFirst l j := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl, lift⟩ | ⟨_, _, _, rfl⟩ |
    ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ |
    ⟨_, _, _, _, _, rfl, _, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  all_goals try exact True.intro
  intro x i small
  exact lift.fixed x i (pass.fresh (by rwa [size]))

private theorem fixesFirst_of_matches {sub : ℕ → ℕ} {compare : SlotComparison source}
    {ps : List (ScheduledPreparedPosition source (E.n + E.k))}
    {qs : List (ScheduledPreparedPosition source (D.n + D.k))}
    (pairs : List.Forall₂ (fun x y => p.PositionMatch sub x y compare) ps qs) :
    ScheduledPreparedPosition.AllSteps qs (Instruction.FixesFirst (D.n - E.n)) := by
  induction pairs with
  | nil => intro i hi; exact (List.not_mem_nil hi).elim
  | @cons a b xs ys pair _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | later
    · obtain ⟨g, seq, _, same, action, _, _⟩ := pair
      exact fixesFirst_of_step same.2.2.1 same.2.2.2 action
    · exact ih i later

/-- All affine changes in a retest act as the identity on the
leading block of newly inserted parameters.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–239`. -/
theorem Chronological.fixesFirst {sub : ℕ → ℕ} {compare : SlotComparison source}
    (paired : p.Chronological sub compare) :
    ScheduledPreparedPosition.AllSteps D.path (Instruction.FixesFirst (D.n - E.n)) := by
  obtain ⟨_, _, skip, bound, selected, matched⟩ := paired
  have rest := fixesFirst_of_matches matched
  have cases : skip = 0 ∨ skip = 1 := by omega
  rcases cases with rfl | rfl
  · exact rest
  · have first := selected rfl
    unfold ScheduledPreparedEndpoint.instructions at first
    cases path : D.path with
    | nil => intro i hi; exact (List.not_mem_nil hi).elim
    | cons a xs =>
      rw [path] at rest first
      have head : a.instruction = .select := by simpa using first
      intro i hi
      rcases List.mem_cons.mp hi with rfl | later
      · rw [head]
        exact True.intro
      · exact rest i later

#print axioms Chronological.fixesFirst

end ScheduledPreparedRetention

namespace ScheduledPreparedChain

variable {Tag : Type} {m k n d : ℕ} {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The physical root map, all scale and free readings and the
first ordinary arguments factor through the same input of the
actual initial chart. -/
def ReadsInitial (H : ScheduledPreparedChain source free Y B)
    (I : ScheduledPreparedEndpoint source) (l : ℕ) : Prop :=
  ∀ x ∈ (Y 0).core.realDomain, ∃ y ∈ I.field.core.realDomain,
    H.rootMap.map x = I.chain.rootMap.map y ∧
    (∀ (i : Fin m) (j : Fin I.m), i.val = j.val → (Y 0).scale x i = I.field.scale y j) ∧
    (∀ (i : Fin k) (j : Fin I.k), i.val = j.val → x (Fin.natAdd n i) = y (Fin.natAdd I.n j)) ∧
    ∀ (i : Fin n) (j : Fin I.n), i.val = j.val → i.val < l →
      x (Fin.castAdd k i) = y (Fin.castAdd I.k j)

private theorem reads_self (H : ScheduledPreparedChain source free Y B) (l : ℕ) :
    H.ReadsInitial H.endpoint l := by
  intro x hx
  refine ⟨x, hx, rfl, ?_, ?_, ?_⟩
  all_goals intro i j eq; obtain rfl := Fin.ext eq
  · rfl
  · rfl
  · intro _; rfl

private theorem reads_precomp {Tag' : Type} {N d' l : ℕ} {c : Space N}
    {Z : Fin (d' + 1) → RealPacketField Tag' F N c} {C : PacketRegimeWitness (Z 0).core}
    {I : ScheduledPreparedEndpoint source} {H : ScheduledPreparedChain source free Y B}
    (old : H.ReadsInitial I l) (K : ScheduledPreparedChain source free Z C)
    (f : RealPacketMap (Y 0) (Z 0)) (root : K.rootMap = H.rootMap.comp f)
    (nodes : ∀ i, f.oldNode i = i) (frees : ∀ i, f.oldFree i = i)
    (ord : ∀ x (i : Fin N), i.val < l →
      ∃ j : Fin n, i.val = j.val ∧ x (Fin.castAdd k i) = f.map x (Fin.castAdd k j)) :
    K.ReadsInitial I l := by
  intro x hx
  obtain ⟨y, hy, hit, scale, fixed, earlier⟩ := old (f.map x) (f.admissible x hx)
  refine ⟨y, hy, ?_, ?_, ?_, ?_⟩
  · rw [root]
    exact hit
  · intro i j eq
    have read := f.current_scale x hx i
    rw [nodes i] at read
    exact read.trans (scale i j eq)
  · intro i j eq
    have read := f.free_input x hx i
    rw [frees i] at read
    exact read.symm.trans (fixed i j eq)
  · intro i j eq hi
    obtain ⟨z, iz, actual⟩ := ord x i hi
    exact actual.trans (earlier z j (iz.symm.trans eq) (iz ▸ hi))

/-- Read the inserted block and the full scale tuple on the
primitive product before all the regular graph substitutions.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,387–400`. -/
theorem reads_initial (H : ScheduledPreparedChain source free Y B) {l : ℕ}
    (graph : H.endpoint.GraphRecipe)
    (passive : ScheduledPreparedPosition.AllSteps H.path (Instruction.FixesFirst l)) :
    H.ReadsInitial H.initial l := by
  unfold ScheduledPreparedEndpoint.GraphRecipe ScheduledPreparedEndpoint.path at graph
  change ScheduledPreparedPosition.AllSteps H.path Instruction.IsGraphStep at graph
  induction H with
  | start | startRetested => exact reads_self _ _
  | absorb H f valid read pos ih =>
    have prev := ih (ScheduledPreparedPosition.allSteps_append.mp passive).1
      (ScheduledPreparedPosition.allSteps_append.mp graph).1
    exact reads_precomp prev (H.absorb f valid read pos) read.storedMap.toRealPacketMap rfl (fun _ => rfl) (fun _ => rfl)
      (fun x i _ => ⟨i, rfl, rfl⟩)
  | narrow H U W ready cut ih =>
    have prev := ih (ScheduledPreparedPosition.allSteps_append.mp passive).1
      (ScheduledPreparedPosition.allSteps_append.mp graph).1
    exact reads_precomp prev (H.narrow U W ready cut) (cut.scheduledScalarMap ready).toRealPacketMap rfl
      (fun _ => rfl) (fun _ => rfl) (fun x i _ => ⟨i, rfl, rfl⟩)
  | adjust _ _ _ _ _ ih | subsequence _ _ _ ih =>
    exact ih (ScheduledPreparedPosition.allSteps_append.mp passive).1
      (ScheduledPreparedPosition.allSteps_append.mp graph).1
  | move H change step ih =>
    obtain ⟨graph₁, ok⟩ := ScheduledPreparedPosition.allSteps_append.mp graph
    obtain ⟨passive₁, fixed⟩ := ScheduledPreparedPosition.allSteps_append.mp passive
    cases change with
    | passive | «section» => exact False.elim ok
    | affine _ c L =>
      apply reads_precomp (ih passive₁ graph₁) (H.move _ step) (step.scalarMap 0) rfl (fun _ => rfl) (fun _ => rfl)
      intro x i small
      refine ⟨i, rfl, ?_⟩
      exact ((affinePacketInput_ordinary (k := k) H.endpoint.b c L x i).trans (fixed (packetOrdinaryInput x) i small)).symm
  | implicit H idx ready reg step ih =>
    have prev := ih (ScheduledPreparedPosition.allSteps_append.mp passive).1
      (ScheduledPreparedPosition.allSteps_append.mp graph).1
    apply reads_precomp prev (H.implicit idx ready reg step) (step.scalarMap 0) rfl (fun _ => rfl) (fun _ => rfl)
    intro x i _
    refine ⟨Fin.castAdd _ i, rfl, ?_⟩
    change _ = realOrdinaryGraphInput x (step.branch.value x) _
    simp only [realOrdinaryGraphInput, Fin.append_left, packetOrdinaryInput]

#print axioms reads_initial

end ScheduledPreparedChain
end Hilbert16.CleanRoom
