import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonInsertion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Identifying the same insertion at different ordinary dimensions -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.CleanRoom.ScheduledPreparedRetention

variable {J Y : ScheduledPreparedEndpoint source}
    {p : ScheduledPreparedRetention D E} {r : ScheduledPreparedRetention J Y}
    {ξ : Fin (E.n+E.k)} {η : Fin (Y.n+Y.k)}

/-- The leading ordinary block is indexed from the left. A
free input is indexed relative to the free block of each chart.
Source: `05-elimination.tex:103–135,233–239,836–849`. -/
def ScheduledSameInput (E Y : ScheduledPreparedEndpoint source)
    (ξ : Fin (E.n+E.k)) (η : Fin (Y.n+Y.k)) : Prop :=
  (∃ (i : Fin E.n) (j : Fin Y.n), i.val = j.val ∧ ξ = Fin.castAdd E.k i ∧ η = Fin.castAdd Y.k j) ∨
  (∃ (i : Fin E.k) (j : Fin Y.k), i.val = j.val ∧ ξ = Fin.natAdd E.n i ∧ η = Fin.natAdd Y.n j)

private theorem free_pair {a b c d : ℕ} (left : a = c) (right : b = d)
    {f : Fin a ↪o Fin b} {g : Fin c ↪o Fin d} (same : HEq f g)
    {i : Fin b} {j : Fin d} (eq : i.val = j.val) (out : i ∉ range f) : j ∉ range g := by
  subst c d
  rwa [← eq_of_heq same, ← Fin.ext eq]

theorem scheduled_matching_parameter (ins : r.sameInsertion p) (old : D.k = J.k) (new : E.k = Y.k)
    (pass : r.Passive) (fresh : ξ ∉ range p.position) :
    ∃ η, ScheduledSameInput E Y ξ η ∧ η ∉ range r.position := by
  induction ξ using Fin.addCases with
  | left i =>
    have small : i.val < E.n - D.n := by
      by_contra! h
      let z : Fin D.n := ⟨i.val - (E.n - D.n), by omega⟩
      have eq : p.ordinary z = i := Fin.ext ((ins.2.2.1.1 z).trans (Nat.add_sub_of_le h))
      exact fresh ⟨Fin.castAdd D.k z, by rw [position, Fin.addCases_left, eq]⟩
    have later : i.val < Y.n - J.n := small.trans_eq ins.2.2.2
    let j : Fin Y.n := ⟨i.val, by omega⟩
    refine ⟨Fin.castAdd Y.k j, Or.inl ⟨i, j, rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨z, eq⟩
    induction z using Fin.addCases with
    | left z =>
      rw [position, Fin.addCases_left] at eq
      exact pass.fresh (i := j) later ⟨z, Fin.castAdd_inj.mp eq⟩
    | right z =>
      have h := congrArg Fin.val eq
      simp only [position, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd] at h
      omega
  | right i =>
    let j : Fin Y.k := ⟨i.val, by omega⟩
    have off : i ∉ range p.free := by
      rintro ⟨l, rfl⟩
      exact fresh ⟨Fin.natAdd D.n l, by rw [position, Fin.addCases_right]⟩
    have outside := free_pair old new ins.2.1 (i := i) (j := j) rfl off
    refine ⟨Fin.natAdd Y.n j, Or.inr ⟨i, j, rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨z, eq⟩
    induction z using Fin.addCases with
    | left z =>
      have h := congrArg Fin.val eq
      simp only [position, Fin.addCases_left, Fin.val_castAdd, Fin.val_natAdd] at h
      omega
    | right z =>
      rw [position, Fin.addCases_right] at eq
      exact outside ⟨z, Fin.natAdd_injective _ _ eq⟩

private theorem added_ordinary (pass : p.Passive) {i : Fin E.n}
    (fresh : Fin.castAdd E.k i ∉ range p.position) :
    Tendsto (fun a => E.anchors.point a (Fin.castAdd E.k i)) atTop (𝓝 0) := by
  have zero := pass.2 i (by
    rintro ⟨l, rfl⟩
    exact fresh ⟨Fin.castAdd D.k l, by rw [position, Fin.addCases_left]⟩)
  have lim := tendsto_pi_nhds.mp E.anchors.ordinary_converges i
  rw [zero] at lim
  exact lim

theorem ScheduledSameInput.displacement (pair : ScheduledSameInput E Y ξ η)
    (before : p.Passive) (after : r.Passive) (left : ξ ∉ range p.position) (right : η ∉ range r.position)
    (start : Y.chain.initial = E.chain.initial)
    {s : ℕ → ℕ} (strict : StrictMono s) (clock : Y.chain.index = E.chain.index ∘ s) :
    Tendsto (fun a => E.anchors.point (s a) ξ - Y.anchors.point a η) atTop (𝓝 0) := by
  rcases pair with ⟨i, j, _, rfl, rfl⟩ | ⟨i, j, eq, rfl, rfl⟩
  · have lim := ((added_ordinary before left).comp strict.tendsto_atTop).sub (added_ordinary after right)
    rw [sub_zero] at lim
    exact lim
  · exact scheduled_free_difference start strict clock j i eq.symm


#print axioms scheduled_matching_parameter
#print axioms ScheduledSameInput.displacement

end Hilbert16.CleanRoom.Route
