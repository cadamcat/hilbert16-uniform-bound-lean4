import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteOperations
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Room
import Hilbert16.LocalElimination.TestLaws
/-! # Appending a formed field to a prepared raw product -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section AppendPreparedRawLibrary

open Set Filter Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open Hilbert16.EliminationCharts Hilbert16.LocalElimination

variable {d : ℕ} {Y : Fin (d + 1) → RealPacketField Tag F n b}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}

/-- Read the formed field and the original raw slots on its common product.
The prepared record is the one supplied by the actual formation.
Source: `04-calculus.tex:197–205,223–241,409–429,1068–1105`. -/
theorem PreparedRawReady.append_on_cut (raw : PreparedRawReady LaterWords Y)
    (Q : RealPacketField Tag F n b) (formed : PacketRestriction (Y 0).core Q.core)
    (inside : ∀ i, Inside (Y i).core Q.core.ordinaryDomain Q.core.freeDomain)
    (record : PreparedRecorded LaterWords
      (recut (Y 0).core Q.core.ordinaryDomain Q.core.freeDomain (inside 0))
      (Fin.snoc (fun i => recut (Y i).core Q.core.ordinaryDomain Q.core.freeDomain (inside i)) Q.core)) :
    ∃ out : Fin (d + 1 + 1) → RealPacketField Tag F n b,
      PreparedRawReady LaterWords out ∧ out (Fin.last (d + 1)) = Q ∧
      (∀ i, ProductRestriction (Y i) (out i.castSucc) Q.core.ordinaryDomain Q.core.freeDomain) ∧
      ∀ i, (out i.castSucc).core = recut (Y i).core Q.core.ordinaryDomain Q.core.freeDomain (inside i) := by
  let U := Q.core.ordinaryDomain
  let W := Q.core.freeDomain
  let cut (i : Fin (d + 1)) := recutField U W (Y i) (inside i)
    (show ComplexDatumLaw (recut (Y i).core U W (inside i)) by
      simpa only [Fin.snoc_castSucc] using record.complex i.castSucc)
  let out : Fin (d + 1 + 1) → RealPacketField Tag F n b := Fin.snoc cut Q
  have output_eq : out (Fin.last (d + 1)) = Q :=
    Fin.snoc_last (α := fun _ => RealPacketField Tag F n b) Q cut
  have old_eq (j : Fin (d + 1)) : out j.castSucc = cut j :=
    Fin.snoc_castSucc (α := fun _ => RealPacketField Tag F n b) Q cut j
  have zero : (0 : Fin (d + 1)).castSucc = 0 := Fin.ext rfl
  have first : out 0 = cut 0 := by simpa only [zero] using old_eq 0
  have cores : (fun i => (out i).core) =
      Fin.snoc (fun i => recut (Y i).core U W (inside i)) Q.core := by
    funext j
    induction j using Fin.lastCases with
    | last => rw [output_eq, Fin.snoc_last]
    | cast j => rw [old_eq, Fin.snoc_castSucc] <;> rfl
  have oldDomain : (out 0).core.realDomain = productSet U W := by rw [first] <;> rfl
  have domain (i : Fin (d + 1 + 1)) : (out i).core.realDomain = (out 0).core.realDomain := by
    rw [oldDomain]
    induction i using Fin.lastCases with
    | last =>
      rw [output_eq]
      ext x
      exact Q.core.real_domain_product x
    | cast j => rw [old_eq] <;> rfl
  have compatible : Compatible (out 0).core (fun i => (out i).core) := by
    rw [first, cores]
    intro j
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      have atLast : Q.core.realDomain = (cut 0).core.realDomain := by
        simpa only [first, output_eq] using domain (Fin.last (d + 1))
      exact ⟨formed.backgroundAtlas, formed.background, formed.logarithm, formed.lift, atLast.subset,
        fun R => ⟨R, R.refines_refl, fun T => Eventually.of_forall fun x =>
          atLast.symm.subset (T.point_admissible x)⟩⟩
    | cast j =>
      rw [Fin.snoc_castSucc]
      have same := raw.2.2.1 j
      exact ⟨same.backgroundAtlas, same.background, same.logarithm, same.lift, Subset.rfl,
        fun R => ⟨R, R.refines_refl, fun T => Eventually.of_forall T.point_admissible⟩⟩
  refine ⟨out, ⟨?_, ?_, compatible, domain⟩, output_eq, ?_, ?_⟩
  · rwa [first, cores]
  · rw [first]
    exact raw.2.1
  · intro i
    rw [old_eq]
    exact recutField_restriction U W (Y i) (inside i) _
  · intro i
    rw [old_eq]
    rfl

/-- Read the formed field and the original raw fields on its product. -/
theorem PreparedRawReady.append (raw : PreparedRawReady LaterWords Y)
    (Q : RealPacketField Tag F n b) (formed : PacketRestriction (Y 0).core Q.core)
    (inside : ∀ i, Inside (Y i).core Q.core.ordinaryDomain Q.core.freeDomain)
    (record : PreparedRecorded LaterWords
      (recut (Y 0).core Q.core.ordinaryDomain Q.core.freeDomain (inside 0))
      (Fin.snoc (fun i => recut (Y i).core Q.core.ordinaryDomain Q.core.freeDomain (inside i)) Q.core)) :
    ∃ out : Fin (d + 1 + 1) → RealPacketField Tag F n b,
      PreparedRawReady LaterWords out ∧ out (Fin.last (d + 1)) = Q ∧
      ∀ i, ProductRestriction (Y i) (out i.castSucc) Q.core.ordinaryDomain Q.core.freeDomain := by
  obtain ⟨out, ready, last, restrictions, _⟩ := raw.append_on_cut Q formed inside record
  exact ⟨out, ready, last, restrictions⟩

#print axioms PreparedRawReady.append_on_cut
#print axioms PreparedRawReady.append

end AppendPreparedRawLibrary

open Set Hilbert16.Blueprint.Elimination

variable {d : ℕ} {Y : Fin (d + 1) → RealPacketField Tag F n b}
  {A : PacketRegimeWitness (Y 0).core} {v : Space (n + k) → ℝ}
  {spec : PacketCore Tag F n b → Prop} {K : PacketCore Tag F n b}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}

/-- The selected prepared operation extends the real product at exactly
its returned cut. Source: `04-calculus.tex:185–241,407–432,623–652`. -/
theorem PreparedRawReady.append_operation (ready : PreparedRawReady LaterWords Y)
    (done : Calculation.RouteOperationDone LaterWords (fun i => (Y i).core) A v spec K)
    (inside : ∀ i, Inside (Y i).core K.ordinaryDomain K.freeDomain)
    (record : PreparedRecorded LaterWords (recut (Y 0).core K.ordinaryDomain K.freeDomain (inside 0))
      (Fin.snoc (fun i => recut (Y i).core K.ordinaryDomain K.freeDomain (inside i)) K)) :
    ∃ out : Fin (d + 1 + 1) → RealPacketField Tag F n b,
      PreparedRawReady LaterWords out ∧ out (Fin.last (d + 1)) = done.field ∧
      (∀ i, ProductRestriction (Y i) (out i.castSucc) K.ordinaryDomain K.freeDomain) ∧
      EqOn (out (Fin.last (d + 1))).value v K.realDomain := by
  obtain ⟨out, prepared, last, restrictions⟩ := ready.append done.field done.1 inside record
  exact ⟨out, prepared, last, restrictions, last.symm ▸ done.field_value⟩

#print axioms PreparedRawReady.append_operation

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
