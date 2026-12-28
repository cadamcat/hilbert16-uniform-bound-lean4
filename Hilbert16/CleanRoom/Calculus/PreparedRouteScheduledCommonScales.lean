import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonBackground
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitialProjection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.EliminationNumerics.MonomialTools
/-! # The scale tuple of the same inserted chain on two independent products -/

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

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

private theorem scale_comparison {T U : Type} {m M k K n N a d : ℕ}
    {F : FlagSignature m k} {G : FlagSignature M K} {H : FlagSignature a d}
    {b : Space n} {c : Space N}
    (scales : m = a) (free : k = d) (shape : HEq F H)
    (scales' : M = a) (free' : K = d) (shape' : HEq G H)
    (X : RealPacketField T F n b) (Y : RealPacketField U G N c)
    {x : Space (n+k)} {y : Space (N+K)}
    (hx : x ∈ X.core.realDomain) (hy : y ∈ Y.core.realDomain)
    (retained : Set (Fin a))
    (old : ∀ i ∈ retained, X.scale x (Fin.cast scales.symm i) = Y.scale y (Fin.cast scales'.symm i))
    (onFree : ∀ (i : Fin k) (j : Fin K), i.val = j.val → x (Fin.natAdd n i) = y (Fin.natAdd N j))
    (rows : ∀ i ∉ retained, i ∉ range H.freeNode →
      X.core.realBackgroundFunction x (Fin.cast scales.symm i) =
      Y.core.realBackgroundFunction y (Fin.cast scales'.symm i)) :
    ∀ i : Fin a, X.scale x (Fin.cast scales.symm i) = Y.scale y (Fin.cast scales'.symm i) := by
  subst M K m k
  have h : F = H := eq_of_heq shape
  have g : G = H := eq_of_heq shape'
  subst F G
  rw [RealPacketField.scale_eq_real _ _ hx, RealPacketField.scale_eq_real _ _ hy] at old ⊢
  change ∀ i, X.core.realScaleFunction x i = Y.core.realScaleFunction y i
  intro first
  apply EliminationNumerics.downward_induction first
    (fun i => X.core.realScaleFunction x i = Y.core.realScaleFunction y i) _ first le_rfl
  intro i _ ih
  by_cases kept : i ∈ retained
  · exact old i kept
  by_cases independent : i ∈ range H.freeNode
  · obtain ⟨j, rfl⟩ := independent
    rw [Target.independent X.core x hx j, Target.independent Y.core y hy j]
    exact onFree j j rfl
  have row : X.core.realBackgroundFunction x i = Y.core.realBackgroundFunction y i :=
    rows i kept independent
  have log : Real.log (X.core.realScaleFunction x i) = Real.log (Y.core.realScaleFunction y i) := by
    rw [Target.dependent X.core x hx i independent, Target.dependent Y.core y hy i independent, row]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : i < j
    · rw [ih j hj]
    · rw [H.triangular i j (not_lt.mp hj), zero_mul, zero_mul]
  have pos : 0 < X.core.realScaleFunction x i := by
    rw [X.core.realScale_identity x hx]
    exact Real.exp_pos _
  have pos' : 0 < Y.core.realScaleFunction y i := by
    rw [Y.core.realScale_identity y hy]
    exact Real.exp_pos _
  simpa only [Real.exp_log pos, Real.exp_log pos'] using congrArg Real.exp log

namespace ScheduledRebasedStart

variable {a d l : ℕ} {G : FlagSignature a d} {O : OrdinaryFlag G l} {S : FlagSaturation O}

set_option maxHeartbeats 600000 in
/-- The triangular equations propagate agreement of old scales,
free entries and inserted background germs to all scales.
Source: `02-flags.tex:94–130`, `05-elimination.tex:103–155,836–849`. -/
theorem common_scales (start : ScheduledRebasedStart S E) (same : D.chain.initial = E.chain.initial)
    (old : E.NoCut) (good : D.NoCut)
    (left : Nonempty (E.InitialProjection E.chain.initial (S.ordinaryCount - l)))
    (right : Nonempty (D.InitialProjection D.chain.initial (S.ordinaryCount - l)))
    (size : S.ordinaryCount - l ≤ E.n) (size' : S.ordinaryCount - l ≤ D.n)
    (f : Space (D.n+D.k) → Space (E.n+E.k)) (moves : Tendsto f D.sourceFilter E.sourceFilter)
    (smooth : Continuous f)
    (front : ∀ x (i : Fin E.n) (j : Fin D.n), i.val = j.val → i.val < S.ordinaryCount - l →
      f x (Fin.castAdd E.k i) = x (Fin.castAdd D.k j))
    (free : ∀ x (i : Fin E.k) (j : Fin D.k), i.val = j.val →
      f x (Fin.natAdd E.n i) = x (Fin.natAdd D.n j))
    (read : ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x, ∀ i ∈ range S.oldNode,
      ∀ (e : Fin E.m) (b : Fin D.m), e.val = i.val → b.val = i.val →
        D.field.scale y b = E.field.scale (f y) e) :
    ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x, ∀ (e : Fin E.m) (b : Fin D.m), e.val = b.val →
        D.field.scale y b = E.field.scale (f y) e := by
  obtain ⟨he, ke, sig⟩ := start.signature_at
  obtain ⟨hd, kd, sig'⟩ := (start.same_start (D := D) same).signature_at
  have extra : ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x, ∀ i ∉ range S.oldNode, i ∉ range S.signature.freeNode →
      D.field.core.realBackgroundFunction y (Fin.cast hd.symm i) =
      E.field.core.realBackgroundFunction (f y) (Fin.cast he.symm i) := by
    suffices h : ∀ᶠ x in D.sourceFilter, ∀ i : Fin S.scaleCount, ∀ᶠ y in 𝓝 x, i ∉ range S.oldNode →
        i ∉ range S.signature.freeNode → D.field.core.realBackgroundFunction y (Fin.cast hd.symm i) =
          E.field.core.realBackgroundFunction (f y) (Fin.cast he.symm i) from h.mono fun _ hx => eventually_all.mpr hx
    apply eventually_all.mpr
    intro i
    by_cases h : i ∉ range S.oldNode ∧ i ∉ range S.signature.freeNode
    · have act := start.common_row same old good left right size size' f moves smooth front i h.1 h.2
        (Fin.cast he.symm i) (Fin.cast hd.symm i) rfl rfl
      exact act.mono fun _ hx => hx.mono fun _ hy _ _ => hy
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ h₁ h₂ => (h ⟨h₁,h₂⟩).elim
  filter_upwards [extra, read, good.source_inside, moves.eventually old.source_inside] with x more retained hx hx'
  filter_upwards [more, retained, D.field.core.realDomain_open.mem_nhds hx,
    (smooth.continuousAt (x := x)).eventually (E.field.core.realDomain_open.mem_nhds hx')] with y hy eq hy₁ hy₂ e b same
  have all := scale_comparison hd kd sig' he ke sig D.field E.field hy₁ hy₂ (range S.oldNode)
    (fun i hi => eq i hi _ _ rfl rfl) (fun i j h => (free y j i h.symm).symm) hy
  have hh := all (Fin.cast hd b)
  rwa [show Fin.cast hd.symm (Fin.cast hd b) = b from Fin.ext rfl,
    show Fin.cast he.symm (Fin.cast hd b) = e from Fin.ext same.symm] at hh

end ScheduledRebasedStart

#print axioms ScheduledRebasedStart.common_scales

end Hilbert16.CleanRoom.Route
