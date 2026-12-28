import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteAngular
import Hilbert16.CleanRoom.Calculus.PreparedRouteBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawStack
import Hilbert16.CleanRoom.Calculus.PreparedRouteReaders
import Hilbert16.CleanRoom.Calculus.PreparedRouteStore
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # The formula and graph laws on reached prepared charts -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.Route

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {later : LaterWordsFamily} {source : RootCertificate P A}

abbrev RouteAdmission :=
  ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b), AngularAdmission C

/-- A positive slot in a reached raw stack carries the angular
datum estimates at that datum's actual admitted family.
Source: `04-calculus.tex:197–205,494–605,1068–1105`. -/
def PreparedRawAngular (later : LaterWordsFamily) (source : RootCertificate P A)
    (admission : RouteAdmission) : Prop :=
  ∀ {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
    {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core},
    PreparedRawStack later source free Y B →
    ∀ e, (Y e).Positive → AngularDatumAdmitted (admission (Y e).core)

/-- The three inputs of the prepared formula and regular graph
calculation on already reached products.
Source: `04-calculus.tex:185–241,494–605,663–694,927–1105`. -/
structure PreparedRouteLaws (later : LaterWordsFamily) (source : RootCertificate P A)
    : Prop where
  formation : PreparedFormationOn later source
  servedLists : PreparedServedHistories later source
  solves : PreparedSolvesReachedSquares later source

variable {admission : RouteAdmission}
  {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The angular estimate on the positive computed result is read at the
actual last slot of the prepared store. Source: `04-calculus.tex:197–205,494–605,1068–1105`. -/
theorem PreparedRawAngular.result (angular : PreparedRawAngular later source admission)
    (H : PreparedRawStack later source free Y B) (f : PacketFormula (d + 1) n m k)
    (valid : Stage.wellFormed Y B f)
    (read : (PreparedState.initial (A := B) H.ready).Reading (f.value Y))
    (positive : (read.next.fields read.slot).Positive) :
    AngularDatumAdmitted (admission (read.next.fields read.slot).core) := by
  let stored := H.store H.ready f valid read
  have pos : (read.stored (Fin.last (d + 1))).Positive := by rwa [read.stored_last]
  have estimate := angular stored (Fin.last (d + 1)) pos
  rwa [read.stored_last] at estimate

#print axioms PreparedRawAngular.result

end Hilbert16.CleanRoom.Route
