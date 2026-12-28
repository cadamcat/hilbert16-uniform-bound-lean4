import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedCut
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # The common chart of a raw library -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts

variable {T : Type} {m k n d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d+1) → RealPacketField T F n b}

namespace RawReady

variable (h : RawReady Y) (B : PacketRegimeWitness (Y 0).core)

include h in
/-- The selected calculation returns its full accumulated list and the actual value. -/
theorem result (f : PacketFormula (d+1) n m k) {R : RealPacketField T F n b}
    (ok : f.interpret Y B = some R) :
    Result (fun i => (Y i).core) B (f.value Y) R :=
  PacketFormula.result Y B h.1 h.2.2.1 h.2.2.2 (fun i =>
    positive_on_cut (A := B) (P := Y i) (h.2.2.1 i) (fun _ _ => rfl)
      (realLeadingSeparation (h.1.complex i).choose)) f ok

include h in
theorem narrow (U : Set (Space n)) (W : Set (Space k)) (room : Stage.cuttable Y U W) :
    RawReady (cut Y U W room) := by
  refine ⟨room.choose_spec,h.2.1,?_,fun _ => rfl⟩
  intro i
  have H := h.2.2.1 i
  exact ⟨H.backgroundAtlas,H.background,H.logarithm,H.lift,Subset.rfl,
    fun R => ⟨R,R.refines_refl,fun T => Eventually.of_forall T.point_admissible⟩⟩

include h in
theorem append (f : PacketFormula (d+1) n m k) (ok : (f.interpret Y B).isSome)
    (room : canStore Y B f ok) : RawReady (store Y B f ok room) := by
  have produced := PacketFormula.interpret_restriction Y B h.2.2.1 f (Option.some_get ok).symm
  have compat : Compatible (Y 0).core (fun i => (stored Y B f ok i).core) := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [stored,Fin.snoc_last] using produced
    | cast j => simpa only [stored,Fin.snoc_castSucc] using h.2.2.1 j
  have pos : (stored Y B f ok 0).Positive := by
    change (stored Y B f ok (0 : Fin (d+1)).castSucc).Positive
    simpa only [stored,Fin.snoc_castSucc] using h.2.1
  refine ⟨room.choose_spec,pos,?_,fun _ => rfl⟩
  intro i
  exact ⟨(compat i).backgroundAtlas.trans (compat 0).backgroundAtlas.symm,
    (compat i).background.trans (compat 0).background.symm,
    (compat i).logarithm.trans (compat 0).logarithm.symm,
    (compat i).lift.trans (compat 0).lift.symm,Subset.rfl,
    fun R => ⟨R,R.refines_refl,fun T => Eventually.of_forall T.point_admissible⟩⟩

#print axioms result
#print axioms narrow
#print axioms append

end RawReady
end Hilbert16.CleanRoom.Stage
