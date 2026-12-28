import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.PacketReferenceTargets
/-! # Indexing the sequence after adding a scalar -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  (Y : Fin (d + 1) → RealPacketField Tag F n b) (B : PacketRegimeWitness (Y 0).core)

/-- A cut retaining all the specified points keeps their determinations.
Source: `05-elimination.tex:35–48,691–705`. -/
def cutAnchors (U : Set (Space n)) (W : Set (Space k)) (h : cuttable Y U W)
    (points : ∀ a, B.point a ∈ productSet U W) :
    PacketRegimeWitness (cut Y U W h 0).core :=
  ⟨B.point, points, B.ordinary_converges, B.flag, B.flag_saturated, B.flag_scale, B.flag_background⟩

variable (f : PacketFormula (d + 1) n m k) (ok : (f.interpret Y B).isSome)
  (ready : Ready Y) (h : canStore Y B f ok)

theorem store_restriction (ready : Ready Y) (h : canStore Y B f ok) :
    PacketRestriction (Y 0).core (store Y B f ok h 0).core := by
  have H := PacketFormula.interpret_restriction Y B ready.2.2.1 f (Option.some_get ok).symm
  have eq : stored Y B f ok 0 = Y 0 := by
    change stored Y B f ok (0 : Fin (d + 1)).castSucc = _
    rw [stored, Fin.snoc_castSucc]
  have dom := store_domain Y B f ok h 0
  refine ⟨?_, ?_, ?_, ?_, dom.subset.trans H.real_subset, ?_⟩
  · exact congrArg (fun Z => Z.core.backgroundAtlas) eq
  · exact congrArg (fun Z => Z.core.background) eq
  · exact congrArg (fun Z => Z.core.logarithm) eq
  · exact congrArg (fun Z => Z.core.realLift) eq
  · intro R
    obtain ⟨S, refineS, inside⟩ := H.cofinal R
    exact ⟨S, refineS, fun T => (inside T).mono fun _ ht => dom.symm.subset ht⟩

/-- Only the number of skipped initial points is chosen. The anchors
and the flag are then a literal tail. Source: `04-calculus.tex:223–241`. -/
theorem store_tail (ready : Ready Y) (h : canStore Y B f ok) :
    ∃ N : ℕ, ∀ q : ℕ, B.point (q + N) ∈ (store Y B f ok h 0).core.realDomain := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (packetRestriction_eventually_mem_regime (store_restriction Y B f ok ready h) B
      (PacketRequest.nonempty m n k b).some)
  exact ⟨N, fun q => hN _ (Nat.le_add_left N q)⟩

def storeAnchors (ready : Ready Y) (h : canStore Y B f ok) :
    PacketRegimeWitness (store Y B f ok h 0).core :=
  packetRestriction_regime_tail (store_restriction Y B f ok ready h) B
    (store_tail Y B f ok ready h).choose (store_tail Y B f ok ready h).choose_spec

theorem store_point (ready : Ready Y) (h : canStore Y B f ok) (a : ℕ) :
    (storeAnchors Y B f ok ready h).point a =
      B.point (a + (store_tail Y B f ok ready h).choose) := rfl

#print axioms cutAnchors
#print axioms storeAnchors

end Hilbert16.CleanRoom.Stage
