import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledArguments
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSubstitutionCost
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.PrefixSupport
/-! # Paired independent inputs of the center and the replay -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

/-- Two positions at the same stage of a replay. The comparison
uses independent inputs, including the unknown of the next regular
equation. Monomials on the lifted chart may be corrected expressions.
Source: `05-elimination.tex:233–245,264–281,307–332,439–489`. -/
structure ScheduledReplayPair (D E : ScheduledPreparedEndpoint source) where
  ordinary : Fin D.n ↪ Fin E.n
  free : Fin D.k ↪o Fin E.k
  base : ∀ i, E.b (ordinary i) = D.b i
  clock : ℕ → ℕ
  strict : StrictMono clock
  maps : E.SendsBalls D (select ordinary free) clock
  center : D.NoCut
  uncut : E.NoCut
  width : Space E.m
  positive : 0 < exponentOfCoordinates E.m width
  slots : Fin (D.d + 1) → PacketFormula (E.d + 1) E.n E.m E.k
  powers : Space D.m → PacketFormula (E.d + 1) E.n E.m E.k

namespace ScheduledReplayPair

variable (R : ScheduledReplayPair D E)

def input := select R.ordinary R.free

def lift (f : PacketFormula (D.d+1) D.n D.m D.k) :=
  f.substitute R.ordinary R.free R.slots R.powers

def Operands (B : ℕ → ℕ) (budget : ℕ) (S : Set (Space D.m)) : Prop :=
  (∀ i, Stage.wellFormed E.slots E.anchors (R.slots i)) ∧
  (∀ γ ∈ S, Stage.wellFormed E.slots E.anchors (R.powers γ)) ∧
  ∀ j a : ℕ, j + a ≤ budget →
    (∀ i, E.Compares R.width j a (value E.slots (R.slots i)) ((D.slots i).value ∘ R.input) ∧
      E.Grows R.width j (B j) ((D.slots i).value ∘ R.input)) ∧
    ∀ γ ∈ S, E.Compares R.width j a (value E.slots (R.powers γ)) (monomialValue D.field γ ∘ R.input) ∧
      E.Grows R.width j (B j) (monomialValue D.field γ ∘ R.input)

variable {R} {B : ℕ → ℕ} {budget next : ℕ} {S S' : Set (Space D.m)}

theorem Operands.mono (h : R.Operands B budget S) (le : next ≤ budget) (sub : S' ⊆ S) :
    R.Operands B next S' := by
  refine ⟨h.1, fun γ hg => h.2.1 γ (sub hg), ?_⟩
  intro j a hja
  have old := h.2.2 j a (hja.trans le)
  exact ⟨old.1, fun γ hg => old.2 γ (sub hg)⟩

theorem Operands.on_balls (h : R.Operands B budget S)
    {s : ℕ → ℕ} {z : ℕ → Space (E.n + E.k)} {p order a : ℕ}
    (near : E.NearSamples s z) (hs : StrictMono s) (power : 1 ≤ p) (le : order + a ≤ budget) :
    OperandBounds z (monomialValue E.field R.width ∘ z) p (frozenSlice E.oldFree z)
      (fun i => (D.slots i).value ∘ R.input) (D.field.scale ∘ R.input)
      (fun i => (E.slots i).value) E.field.scale R.slots R.powers B order a S := by
  intro j hj
  have prev := h.2.2 j a ((Nat.add_le_add_right hj a).trans le)
  exact ⟨fun i => ⟨(prev.1 i).1 near hs power, (prev.1 i).2 near hs power⟩,
    fun γ hγ => ⟨(prev.2 γ hγ).1 near hs power, (prev.2 γ hγ).2 near hs power⟩⟩

#print axioms Operands.mono
#print axioms Operands.on_balls

end ScheduledReplayPair
end Hilbert16.CleanRoom.Route
