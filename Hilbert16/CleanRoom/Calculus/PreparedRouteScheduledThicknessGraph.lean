import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedPosition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlainSteps
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotedGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessStore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The regular thickness substitution at the selected physical point -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The actual graph after the two stores and the regular solve.
The original slot names are retained, all independent coordinates
except the last ordinary one remain inputs, and the transverse
equation holds on the product of the selected graph.
Source: `05-elimination.tex:233–245,345–352,387–400,750–767`. -/
structure ScheduledThicknessGraph (D : ScheduledPreparedEndpoint source)
    (w : Fin (D.d + 1)) (ν : FlagExponent D.m) (c : ℝ) (j : Fin D.n) where
  result : ScheduledPreparedEndpoint source
  chart : AnchoredPacketMap D.field D.anchors result.field
  anchors : result.anchors = chart.anchors
  graph : result.GraphRecipe
  initial : result.chain.initial = D.chain.initial
  index : result.chain.index = D.chain.index ∘ chart.subsequence
  hit : D.chain.Through → result.chain.Through
  fixed : D.chain.FixedFreeAlong id → result.chain.FixedFreeAlong id
  uncut : D.NoCut → result.NoCut
  size : result.n + 1 = D.n
  count : result.k = D.k
  scale : result.m = D.m
  node : ∀ i, (chart.oldNode i).val = i.val
  free : ∀ i, (chart.oldFree i).val = i.val
  ordinary : ∀ x (i : Fin result.n) (j : Fin D.n), i.val = j.val →
    chart.map x (Fin.castAdd D.k j) = x (Fin.castAdd result.k i)
  slot : Fin (D.d + 1) ↪o Fin (result.d + 1)
  name : ∀ i, (slot i).val = i.val
  root : ∀ x ∈ result.field.core.realDomain, result.chain.rootMap.map x = D.chain.rootMap.map (chart.map x)
  reads : ∀ i, ∀ x ∈ result.field.core.realDomain,
    (result.slots (slot i)).value x = (D.slots i).value (chart.map x)
  position : ∃ i, (⟨D, i, chart.map, chart.subsequence, chart.strictMono⟩ :
    ScheduledPreparedPosition source (result.n + result.k)) ∈ result.path
  plain : PlainExtension D result chart.map chart.subsequence chart.strictMono
  equation : ∀ x ∈ result.field.core.realDomain,
    (D.slots w).value (chart.map x) = (c + packetOrdinaryInput (chart.map x) j) * D.field.monomial ν (chart.map x)

section Split

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space 1}
  {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}

private theorem thickness_graph (laws : ScheduledPreparedRouteLaws source)
    (H : ScheduledPreparedChain source free Y B) (recipe : H.endpoint.GraphRecipe)
    (w : Fin (d + 1)) (ν : FlagExponent m) (strict : 0 < ν)
    (c : ℝ) (j : Fin (n + 1))
    {g : Space (n + 1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coefficient : ∀ s, ((Y w).core.tree.array s).coeff 0 = realCoefficientGerm g an)
    (zero : g (Fin.append b u) = 0)
    (slope : fderiv ℝ g (Fin.append b u) (Pi.single (Fin.last n) 1) ≠ 0)
    (calibrated : ∀ a, (Y w).value (B.point a) = (c + packetOrdinaryInput (B.point a) j) *
      (Y 0).monomial ν (B.point a)) :
    Nonempty (ScheduledThicknessGraph H.endpoint w ν c j) := by
  obtain ⟨valid, read, positive, vanish, widthRead⟩ :=
    ScheduledPreparedFormationOn.store_thickness laws.formation H.endpoint ν strict c j
  let f : PacketFormula (d + 1) (n + 1) m k :=
    .mul (.add (.const c) (.ordinary j)) (.monomial (exponentCoordinates m ν))
  let K := H.absorb f valid read positive
  let width := Fin.last (d + 1)
  have eq (a : ℕ) : (read.stored w.castSucc).value (read.storedMap.anchors.point a) =
      1 * (read.stored width).value (read.storedMap.anchors.point a) := by
    have mem := read.storedMap.anchors.admissible a
    have hit : read.storedMap.anchors.point a = B.point (read.storedMap.subsequence a) :=
      read.storedMap.exact_hit a
    rw [one_mul]
    have left := (read.stored_old_value w mem).trans (congrArg (Y w).value hit)
    have right := congrArg (fun x : Space (n + 1 + k) =>
      (c + packetOrdinaryInput x j) * (Y 0).monomial ν x) hit
    exact left.trans ((calibrated _).trans ((widthRead _ mem).trans right).symm)
  have storedCoefficient (s : Bool) : ((read.stored w.castSucc).core.tree.array s).coeff 0 =
      realCoefficientGerm g an :=
    (congrArg (fun tree => (tree.array s).coeff 0) (read.stored_old_tree w)).trans (coefficient s)
  obtain ⟨Tag', Z, N, J, graph, init, index, uncut, hit, fixed,
      position, plain, nodes, frees, ordinary, root, slots, equation⟩ :=
    scheduled_promoted_graph laws K (H.graphRecipe_absorb f valid read positive recipe) w.castSucc width 1
      an storedCoefficient (vanish true) zero slope eq
  let M := read.storedMap.comp N
  refine ⟨⟨J.endpoint, M, rfl, graph, init, index, ?_, ?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_,
    Fin.castSuccOrderEmb.trans Fin.castSuccOrderEmb, fun _ => rfl, root, ?_, ?_, ?_, ?_⟩⟩
  · exact fun h => hit (H.through_absorb f valid read positive h)
  · exact fun h => fixed (H.fixedFreeAlong_comp (v := id) (t := read.storedMap.subsequence)
      h read.storedMap.strictMono)
  · intro noCut
    apply uncut
    simp only [K, ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path,
      ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path,
      ScheduledPreparedPosition.allSteps_append]
    exact ⟨noCut, True.intro⟩
  · exact fun i => congrArg Fin.val (nodes i)
  · exact fun i => congrArg Fin.val (frees i)
  · intro x i j eq
    have same : j = Fin.castAdd 1 i := Fin.ext eq.symm
    subst j
    exact ordinary x i
  · intro j x hx
    exact (slots j.castSucc x hx).trans (read.stored_old_value j (N.admissible x hx))
  · obtain ⟨i, later⟩ := position
    let before : ScheduledPreparedPosition source (n + 1 + k) :=
      ⟨H.endpoint, .absorb f, read.storedMap.map, read.storedMap.subsequence, read.storedMap.strictMono⟩
    let after : ScheduledPreparedPosition source (n + k) :=
      ⟨K.endpoint, i, N.map, N.subsequence, N.strictMono⟩
    have old : before ∈ K.path := List.mem_append_right _ (List.mem_singleton_self _)
    exact ⟨.absorb f, J.beneath_mem after later before old⟩
  · have safe : ∀ γ ∈ f.Monomials, 0 ≤ exponentOfCoordinates m γ := by
      simp only [f, Monomials, Set.empty_union]
      intro γ h
      obtain rfl : γ = exponentCoordinates m ν := h
      rw [exponentOfCoordinates_coordinates]
      exact strict.le
    exact (PlainExtension.store H f valid read positive safe).trans plain
  · intro x hx
    have room := N.admissible x hx
    have same := equation x hx
    rw [one_mul] at same
    exact (read.stored_old_value w room).symm.trans (same.trans (widthRead _ room))

end Split

/-- Store the thickness and solve at the last ordinary input of the
actual endpoint, without a prescribed split of its ordinary base. -/
theorem ScheduledTransverse.solve_thickness {D : ScheduledPreparedEndpoint source} {w : Fin (D.d + 1)}
    (transverse : ScheduledTransverse D w) (laws : ScheduledPreparedRouteLaws source)
    (recipe : D.GraphRecipe) (ν : FlagExponent D.m) (strict : 0 < ν) (c : ℝ) (j : Fin D.n)
    (calibrated : ∀ a, (D.slots w).value (D.anchors.point a) =
      (c + packetOrdinaryInput (D.anchors.point a) j) * D.field.monomial ν (D.anchors.point a)) :
    Nonempty (ScheduledThicknessGraph D w ν c j) := by
  obtain ⟨g, an, z, last, coeff, zero, slope⟩ := transverse
  rcases D with ⟨Tag, m, k, n, d, F, b, Y, B, free, H⟩
  change Fin n at z
  change z.val + 1 = n at last
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = l + 1 := ⟨n - 1, by omega⟩
  have eq : z = Fin.last l := Fin.ext (by rw [Fin.val_last]; omega)
  subst z
  obtain ⟨base, u, rfl⟩ : ∃ (base : Space l) (u : Space 1), b = Fin.append base u :=
    ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
  exact thickness_graph laws H recipe w ν strict c j an coeff zero slope calibrated

#print axioms ScheduledTransverse.solve_thickness

end Hilbert16.CleanRoom.Route
