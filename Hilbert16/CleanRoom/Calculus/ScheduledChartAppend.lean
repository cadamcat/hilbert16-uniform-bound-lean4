import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.MemRealDomain
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.ScheduledChartFormulaFormation
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.LocalElimination.TestLaws
/-! # Appending a formed field to a scheduled raw product -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section AppendPreparedRawLibrary

open Set Filter Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open Hilbert16.EliminationCharts Hilbert16.LocalElimination

variable {d : ℕ} {Y : Fin (d + 1) → RealPacketField Tag F n b}

/-- Read the formed field and the original raw slots on its common product.
The prepared record is the one supplied by the actual formation.
Source: `04-calculus.tex:197–205,223–241,409–429,1068–1105`. -/
theorem ScheduledPreparedRawReady.append_on_cut (raw : ScheduledPreparedRawReady Y)
    (Q : RealPacketField Tag F n b) (formed : PacketRestriction (Y 0).core Q.core)
    (inside : ∀ i, Inside (Y i).core Q.core.ordinaryDomain Q.core.freeDomain)
    (record : ScheduledPreparedRecorded
      (recut (Y 0).core Q.core.ordinaryDomain Q.core.freeDomain (inside 0))
      (Fin.snoc (fun i => recut (Y i).core Q.core.ordinaryDomain Q.core.freeDomain (inside i)) Q.core)) :
    ∃ out : Fin (d + 1 + 1) → RealPacketField Tag F n b,
      ScheduledPreparedRawReady out ∧ out (Fin.last (d + 1)) = Q ∧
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

#print axioms ScheduledPreparedRawReady.append_on_cut

end AppendPreparedRawLibrary

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

namespace Hilbert16.CleanRoom.PacketFormula.ScheduledPreparedState

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- Restrict all earlier slots to the product of the new field and
retain the scheduled list on the restricted chart. The anchors stay
on a literal tail of the old sequence.
Source: `04-calculus.tex:197–241,409–429,623–652`. -/
theorem calculationRead_of_append
    (carry : ∀ {K : PacketCore Tag F n b} {s : ℕ}, ServedChart K →
      (Fin s → PacketCore Tag F n b) → Prop)
    (state : ScheduledPreparedState Y B) (V : ServedChart (Y 0).core)
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power)
    {v : Space (n + k) → ℝ} (Q : RealPacketField Tag F n b)
    (formed : PacketRestriction (state.fields 0).core Q.core)
    (actual : EqOn Q.value v Q.core.realDomain)
    (inside : ∀ i, Inside (state.fields i).core Q.core.ordinaryDomain Q.core.freeDomain)
    (record : ScheduledPreparedRecorded (recut (state.fields 0).core _ _ (inside 0))
      (Fin.snoc (fun i => recut (state.fields i).core _ _ (inside i)) Q.core))
    (listed : carry (((V.restrict state.context).atPower p low high).recut (inside 0))
      (Fin.snoc (fun i => recut (state.fields i).core _ _ (inside i)) Q.core)) :
    ∃ read : state.CalculationRead v, carry ((V.restrict read.next.context).atPower p low high)
      (fun i => (read.next.fields i).core) := by
  obtain ⟨out, prepared, last, restrictions, cores⟩ := state.ready.append_on_cut Q formed inside record
  have zero : (0 : Fin (state.count + 1)).castSucc = 0 := Fin.ext rfl
  have atZero : ProductRestriction (state.fields 0) (out 0) Q.core.ordinaryDomain Q.core.freeDomain := by
    change ProductRestriction (state.fields 0) (out 0) Q.core.ordinaryDomain Q.core.freeDomain
    simpa only [zero] using restrictions 0
  have wall : (out 0).core.realDomain = Q.core.realDomain := by
    ext x
    exact (atZero.mem_realDomain x).trans (Q.core.real_domain_product x).symm
  have onOutput : PacketRestriction (out 0).core Q.core := by
    have compatible := prepared.2.2.1 (Fin.last (state.count + 1))
    change PacketRestriction (out 0).core (out (Fin.last (state.count + 1))).core at compatible
    rw [last] at compatible
    exact compatible
  have cut : PacketRestriction (state.fields 0).core (out 0).core := by
    have same := formed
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
    let mid : Inside (recut (Y i).core _ _ oldCut) Q.core.ordinaryDomain Q.core.freeDomain :=
      oldCore ▸ inside (state.original i)
    have restrict := restrictions (state.original i)
    rw [restrict.ordinary_eq, restrict.free_eq]
    exact ⟨oldCut.of_recut mid, (cores (state.original i)).trans
      ((recut_congr oldCore (inside (state.original i))).trans (recut_recut_eq oldCut mid))⟩
  have anchors (a : ℕ) : regime.point a = B.point (a + (tail + state.skipped)) := by
    rw [reads, state.anchors, Nat.add_assoc]
  let next : ScheduledPreparedState Y B :=
    ⟨state.count + 1, out, regime, prepared, Fin.castSucc ∘ state.original,
      by rw [Function.comp_apply, state.first, zero], packetRestriction_comp state.context cut,
      originalCore, values, tail + state.skipped, anchors⟩
  have value : EqOn (out (Fin.last (state.count + 1))).value v (out 0).core.realDomain := by
    rw [last, wall]
    exact actual
  have keep : state.Retains next :=
    ⟨Fin.castSucc, atZero.domain_subset, fun i x hx =>
      (restrictions i).value x ((prepared.2.2.2 i.castSucc).symm ▸ hx)⟩
  refine ⟨⟨⟨next, Fin.last (state.count + 1), value⟩, keep⟩, ?_⟩
  have head : recut (state.fields 0).core _ _ (inside 0) = (out 0).core := by
    simpa only [zero] using (cores 0).symm
  have chart {K : PacketCore Tag F n b}
      (same : recut (state.fields 0).core _ _ (inside 0) = K)
      (step : PacketRestriction (Y 0).core K) :
      HEq (((V.restrict state.context).atPower p low high).recut (inside 0))
        ((V.restrict step).atPower p low high) := by
    subst K
    rfl
  have transport {K K' : PacketCore Tag F n b} {W : ServedChart K} {W' : ServedChart K'}
      {s : ℕ} {Z Z' : Fin s → PacketCore Tag F n b}
      (same : K = K') (charts : HEq W W') (members : Z = Z') : carry W Z → carry W' Z' := by
    subst K' Z'
    cases charts
    exact id
  change carry ((V.restrict next.context).atPower p low high) (fun i => (out i).core)
  refine transport head (chart head next.context) ?_ listed
  funext i
  induction i using Fin.lastCases with
  | last => rw [Fin.snoc_last, last]
  | cast i => rw [Fin.snoc_castSucc, cores]

theorem readsOnChart_of_listedAppend
    (state : ScheduledPreparedState Y B) (V : ServedChart (Y 0).core) (order : ℕ)
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power) {near : ℕ → Set (ComplexSpace n)}
    {v : Space (n + k) → ℝ} (Q : RealPacketField Tag F n b)
    (formed : PacketRestriction (state.fields 0).core Q.core)
    (actual : EqOn Q.value v Q.core.realDomain)
    (inside : ∀ i, Inside (state.fields i).core Q.core.ordinaryDomain Q.core.freeDomain)
    (record : ScheduledPreparedRecorded (recut (state.fields 0).core _ _ (inside 0))
      (Fin.snoc (fun i => recut (state.fields i).core _ _ (inside i)) Q.core))
    (listed : ScheduledPreparedListedOn (((V.restrict state.context).atPower p low high).recut (inside 0))
      near order (Fin.snoc (fun i => recut (state.fields i).core _ _ (inside i)) Q.core)) :
    state.ReadsOnChart V order v := by
  obtain ⟨read, after⟩ := calculationRead_of_append
    (fun W Z => ScheduledPreparedListedOn W near order Z) state V low high Q formed actual inside record listed
  exact ⟨read, p, low, high, near, after⟩

#print axioms calculationRead_of_append
#print axioms readsOnChart_of_listedAppend

end Hilbert16.CleanRoom.PacketFormula.ScheduledPreparedState
