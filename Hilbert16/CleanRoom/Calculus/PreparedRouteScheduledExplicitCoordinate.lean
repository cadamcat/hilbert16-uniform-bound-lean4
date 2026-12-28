import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCoordinateGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Exposing an independent transverse argument -/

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

/-- A regular change of coordinates retaining a named argument
that now agrees with the transverse field throughout the graph.
The recorded position allows estimates to be pulled back on
independent neighborhoods.
Source: `05-elimination.tex:233–269,345–352`. -/
structure ScheduledExplicitCoordinate (D : ScheduledPreparedEndpoint source)
    (w : Fin (D.d + 1)) (fresh : Fin D.n) where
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
  axis : Fin result.n
  axis_val : axis.val = fresh.val
  centered : result.b axis = 0
  equation : ∀ x ∈ result.field.core.realDomain,
    (D.slots w).value (chart.map x) = x (Fin.castAdd result.k axis)

theorem ScheduledTransverse.solve_coordinate {D : ScheduledPreparedEndpoint source} {w : Fin (D.d + 1)}
    (transverse : ScheduledTransverse D w) (laws : ScheduledPreparedRouteLaws source)
    (recipe : D.GraphRecipe) (fresh : Fin D.n) (before : fresh.val + 1 < D.n)
    (centered : D.b fresh = 0)
    (calibrated : ∀ a, (D.slots w).value (D.anchors.point a) = D.anchors.point a (Fin.castAdd D.k fresh)) :
    Nonempty (ScheduledExplicitCoordinate D w fresh) := by
  obtain ⟨g, an, z, last, coeff, zero, slope⟩ := transverse
  rcases D with ⟨Tag, m, k, n, d, F, b, Y, B, free, H⟩
  change Fin n at z
  change z.val + 1 = n at last
  change Fin n at fresh
  change fresh.val + 1 < n at before
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = l + 1 := ⟨n - 1, by omega⟩
  have eq : z = Fin.last l := Fin.ext (by rw [Fin.val_last]; omega)
  subst z
  obtain ⟨base, u, rfl⟩ : ∃ (base : Space l) (u : Space 1), b = Fin.append base u :=
    ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
  let i : Fin l := ⟨fresh.val, by omega⟩
  have same : fresh = i.castSucc := Fin.ext rfl
  change Fin.append base u fresh = 0 at centered
  rw [same] at centered
  have h : base i = 0 := (Fin.append_left base u i).symm.trans centered
  change ∀ a, (Y w).value (B.point a) = B.point a (Fin.castAdd k fresh) at calibrated
  rw [same] at calibrated
  obtain ⟨Tag', Z, M, J, graph, init, index, uncut, hit, fixed, position, plain,
      nodes, frees, ordinary, root, slots, equation⟩ :=
    scheduled_coordinate_graph laws H recipe w i an coeff (zero.trans h.symm) slope calibrated
  refine ⟨⟨J.endpoint, M, rfl, graph, init, index, hit, fixed, uncut, rfl, rfl, rfl,
    fun j => congrArg Fin.val (nodes j), fun j => congrArg Fin.val (frees j), ?_,
    Fin.castSuccOrderEmb, fun _ => rfl, root, slots, position, plain, i, rfl, h, equation⟩⟩
  intro x j j' heq
  have eq : j' = Fin.castAdd 1 j := Fin.ext heq.symm
  subst j'
  exact ordinary x j

#print axioms ScheduledTransverse.solve_coordinate

end Hilbert16.CleanRoom.Route
