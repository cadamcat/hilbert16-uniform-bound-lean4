import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RefinedRoot
/-! # The initial chart and its permitted flag insertions -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts

/-- All the exogenous additions of a chart can be made before the
first ordinary change. Old free slots stay free, and the remaining old
nodes stay dependent by the flag saturation.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–239,254–262`. -/
inductive Origin {T : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
    {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
    (source : RootCertificate P A) :
    {Tag : Type} → {m k n : ℕ} → {F : FlagSignature m k} → {b : Space n} →
    (X : RealPacketField Tag F n b) → PacketRegimeWitness X.core → Type 1
  | initial (positive : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) :
      Origin source (prepareUniform P source.1.uniform) A
  | expanded (positive : P.Positive) (S : FlagSaturation (packetOrdinaryFlag P.core A))
      (free : Fin k₀ ↪o Fin S.freeCount)
      (eligible : FloorPlan.eligible S free)
      (ok : (Refinement.retest source S free).isSome) :
      Origin source (Refinement.field source S free ok) (Refinement.anchors source S free ok)

variable {T Tag : Type} {m₀ k₀ n₀ m k n : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X : RealPacketField Tag F n b} {B : PacketRegimeWitness X.core}

theorem Origin.positive (O : Origin source X B) : X.Positive := by
  cases O with
  | initial p _ => exact p
  | expanded _ S free _ ok => exact Refinement.positive source S free ok

def Origin.input (O : Origin source X B) : Space (n + k) → Space (n₀ + k₀) := by
  cases O with
  | initial _ _ => exact id
  | expanded _ S free _ _ => exact Refinement.project S free

def Origin.oldNode (O : Origin source X B) : Fin m₀ ↪o Fin m := by
  cases O with
  | initial _ _ => exact (OrderIso.refl _).toOrderEmbedding
  | expanded _ S _ _ _ => exact S.oldNode

def Origin.oldFree (O : Origin source X B) : Fin k₀ ↪o Fin k := by
  cases O with
  | initial _ _ => exact (OrderIso.refl _).toOrderEmbedding
  | expanded _ _ free _ _ => exact free

theorem Origin.uniform (O : Origin source X B) : UniformDatumLaw X.core := by
  cases O with
  | initial _ _ => exact source.1.uniform
  | expanded _ S free _ ok => exact Refinement.law source S free ok

theorem Origin.law (O : Origin source X B) : ComplexDatumLaw X.core :=
  O.uniform.law

/-- The one-member list of the starting scalar is recorded: at the initial chart by the certificate's scalar, at a
refined chart by the choice of the retested packet. -/
theorem Origin.record (O : Origin source X B) : JointGrowth.Recorded X.core (fun _ : Fin 1 => X.core) := by
  cases O with
  | initial _ record => exact record
  | expanded _ S free _ ok => exact Refinement.record source S free ok

def Origin.index (O : Origin source X B) : ℕ → ℕ := by
  cases O with
  | initial _ _ => exact id
  | expanded _ S free _ ok => exact Refinement.clock source S free ok

theorem Origin.strict (O : Origin source X B) : StrictMono O.index := by
  cases O with
  | initial _ _ => exact strictMono_id
  | expanded _ S free _ ok => exact Refinement.clock_strict source S free ok

theorem Origin.hit (O : Origin source X B) (a : ℕ) :
    O.input (B.point a) = A.point (O.index a) := by
  cases O with
  | initial _ _ => rfl
  | expanded _ S free _ ok => exact Refinement.hit source S free ok a

end Hilbert16.CleanRoom
