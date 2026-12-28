import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.MemRealDomain
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteOperations
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawAppend
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.EliminationCharts.PacketRestrictionComposition
/-! # The retained product of a prepared formula calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b}

/-- A prefix of the formula calculation retains the original slot values
and the original anchor points on a literal tail. Its visible fields form
a prepared raw library on the actual current product.
Source: `04-calculus.tex:185–241,407–432,623–652,1068–1105`. -/
structure PreparedState (LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop)
    (Y : Fin (d + 1) → RealPacketField Tag F n b) (A : PacketRegimeWitness (Y 0).core) where
  count : ℕ
  fields : Fin (count + 1) → RealPacketField Tag F n b
  regime : PacketRegimeWitness (fields 0).core
  ready : PreparedRawReady LaterWords fields
  original : Fin (d + 1) → Fin (count + 1)
  first : original 0 = 0
  context : PacketRestriction (Y 0).core (fields 0).core
  original_core : ∀ i,
    ∃ h : Inside (Y i).core (fields (original i)).core.ordinaryDomain (fields (original i)).core.freeDomain,
      (fields (original i)).core = recut (Y i).core _ _ h
  value : ∀ i, EqOn (fields (original i)).value (Y i).value (fields 0).core.realDomain
  skipped : ℕ
  anchors : ∀ a, regime.point a = A.point (a + skipped)

namespace PreparedState

variable {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}
  {A : PacketRegimeWitness (Y 0).core}

/-- The initial prefix reads its own slots and its own anchors. -/
def initial (ready : PreparedRawReady LaterWords Y) : PreparedState LaterWords Y A :=
  ⟨d, Y, A, ready, id, rfl, ready.2.2.1 0,
    fun _ => ⟨inside_self _, (recut_self _ _).symm⟩, fun _ _ _ => rfl, 0, fun _ => rfl⟩

variable (state : PreparedState LaterWords Y A)

/-- One formula step has a restriction of the retained product and the
actual computed final slot. Its following regime uses a literal tail of
the preceding regime. Source: `04-calculus.tex:223–241,623–652`. -/
theorem exists_append {v : Space (n + k) → ℝ} {spec : PacketCore Tag F n b → Prop}
    {Q : PacketCore Tag F n b}
    (done : Calculation.RouteOperationDone LaterWords (fun i => (state.fields i).core) state.regime v spec Q)
    (inside : ∀ i, Inside (state.fields i).core Q.ordinaryDomain Q.freeDomain)
    (record : PreparedRecorded LaterWords (recut (state.fields 0).core Q.ordinaryDomain Q.freeDomain (inside 0))
      (Fin.snoc (fun i => recut (state.fields i).core Q.ordinaryDomain Q.freeDomain (inside i)) Q)) :
    ∃ (next : PreparedState LaterWords Y A) (keep : Fin (state.count + 1) → Fin (next.count + 1))
      (slot : Fin (next.count + 1)), next.original = keep ∘ state.original ∧
        (∀ i, ProductRestriction (state.fields i) (next.fields (keep i)) Q.ordinaryDomain Q.freeDomain) ∧
        next.fields slot = done.field := by
  obtain ⟨out, prepared, last, restrictions, cores⟩ := state.ready.append_on_cut done.field done.1 inside record
  have zero : (0 : Fin (state.count + 1)).castSucc = 0 := Fin.ext rfl
  have atZero : ProductRestriction (state.fields 0) (out 0) Q.ordinaryDomain Q.freeDomain := by
    change ProductRestriction (state.fields 0) (out 0) done.field.core.ordinaryDomain done.field.core.freeDomain
    simpa only [zero] using restrictions 0
  have wall : (out 0).core.realDomain = Q.realDomain := by
    ext x
    exact (atZero.mem_realDomain x).trans (Q.real_domain_product x).symm
  have onOutput : PacketRestriction (out 0).core Q := by
    have compatible := prepared.2.2.1 (Fin.last (state.count + 1))
    change PacketRestriction (out 0).core (out (Fin.last (state.count + 1))).core at compatible
    rw [last] at compatible
    exact compatible
  have cut : PacketRestriction (state.fields 0).core (out 0).core := by
    have same := done.1
    refine ⟨atZero.background_atlas, atZero.background, atZero.logarithm,
      onOutput.lift.symm.trans same.lift, atZero.domain_subset, ?_⟩
    intro R
    obtain ⟨next, refines, enters⟩ := same.cofinal R
    exact ⟨next, refines, fun T => (enters T).mono fun _ here => wall.symm ▸ here⟩
  obtain ⟨tail, regime, reads⟩ := packetRestriction_regime_tail_exists cut state.regime
    (PacketRequest.nonempty m n k b).some
  have values (i : Fin (d + 1)) :
      EqOn (out (state.original i).castSucc).value (Y i).value (out 0).core.realDomain := by
    intro x hx
    have onSlot : x ∈ (out (state.original i).castSucc).core.realDomain := (prepared.2.2.2 _).symm ▸ hx
    exact ((restrictions (state.original i)).value x onSlot).trans (state.value i (atZero.domain_subset hx))
  have originalCore (i : Fin (d + 1)) :
      ∃ h : Inside (Y i).core (out (state.original i).castSucc).core.ordinaryDomain
        (out (state.original i).castSucc).core.freeDomain,
        (out (state.original i).castSucc).core = recut (Y i).core _ _ h := by
    obtain ⟨oldCut, oldCore⟩ := state.original_core i
    let mid : Inside (recut (Y i).core _ _ oldCut) Q.ordinaryDomain Q.freeDomain :=
      oldCore ▸ inside (state.original i)
    have restrict := restrictions (state.original i)
    rw [restrict.ordinary_eq, restrict.free_eq]
    exact ⟨oldCut.of_recut mid, (cores (state.original i)).trans
      ((recut_congr oldCore (inside (state.original i))).trans (recut_recut_eq oldCut mid))⟩
  have anchors (a : ℕ) : regime.point a = A.point (a + (tail + state.skipped)) := by
    rw [reads, state.anchors, Nat.add_assoc]
  let next : PreparedState LaterWords Y A :=
    ⟨state.count + 1, out, regime, prepared, Fin.castSucc ∘ state.original,
      by rw [Function.comp_apply, state.first, zero], packetRestriction_comp state.context cut,
      originalCore, values, tail + state.skipped, anchors⟩
  exact ⟨next, Fin.castSucc, Fin.last (state.count + 1), rfl, restrictions, last⟩

end PreparedState

#print axioms PreparedState.initial
#print axioms PreparedState.exists_append

end Hilbert16.CleanRoom.PacketFormula
