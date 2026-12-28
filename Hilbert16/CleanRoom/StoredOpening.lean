import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.OrdinaryStoreList
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseFixed
import Hilbert16.CleanRoom.ReverseLength
import Hilbert16.CleanRoom.ReverseMonomials
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.ReverseWidth
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.UnchangedSteps
import Hilbert16.Retest.PrefixSupport
/-! # Storing the finite list before the first replacement

The reverse Taylor polynomials of all base slots are stored first.
Next store the reverse polynomials of the required monomials and
the original ordinary coordinates. Every entry remains available
through its original slot when the first equation is formed.
Source: `05-elimination.tex:48–58,84–98,254–269,334–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace StageHistory

variable {Tag : Type} {M K D n : ℕ} {G : FlagSignature M K} {b : Space n}
  {Y : Fin (D + 1) → RealPacketField Tag G (n + 1) (Fin.append b (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

private theorem cast_store_ordinary_opening {m k m' k' d l : ℕ} (hm : m = m') (hk : k = k') (z : Fin l) :
    Change.cast hm hk (Change.store (PacketFormula.ordinary z : PacketFormula d l m k)) =
      Change.store (PacketFormula.ordinary z : PacketFormula d l m' k') := by
  subst hm hk
  rfl

set_option maxHeartbeats 2000000 in
theorem store_before_thickness (calculus : Packages.FormulaPacketClosure source)
    {X : Endpoint source} (V : Segment X H.endpoint H.endpoint)
    (empty : V.changes = [])
    (valid : ∀ (j : ℕ) (c : Change M K), V.changes[j]? = some c → V.validChange j c)
    (depth : ℕ) (w : StageWidth H.endpoint) (hw : w.Regular H.endpoint)
    {r : ℕ} (γ : Fin r → Space M) (nonneg : ∀ t, 0 ≤ exponentOfCoordinates M (γ t)) :
    ∃ (Y' : Fin (D + (D + 1) + r + (n + 1) + 1) →
          RealPacketField Tag G (n + 1) (Fin.append b (0 : Space 1)))
      (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
      (W : Segment X H.endpoint H'.endpoint) (extra : List (Change M K)),
      W.retention = V.retention ∧ W.clock = V.clock ∧
      (∀ j c, W.changes[j]? = some c → W.validChange j c) ∧
      W.changes = reverseBlock n (D + 1) M K depth ++ extra ∧ extra.length = r + (n + 1) ∧
      (∀ c ∈ extra, c.Auxiliary) ∧
      W.StoredStart ∧ H.endpoint.AnchorsKept H'.endpoint W.earlier ∧
      H.endpoint.inputAt H'.endpoint W.earlier = id ∧
      (∃ N : ℕ, ∀ a, H.endpoint.indexAt H'.endpoint W.earlier a = a + N) ∧
      W.earlier.ReverseList (Fin.last n) depth γ ∧
      ∃ v : StageWidth H'.endpoint, HEq v (w.shift (D + 1 + (r + (n + 1)))) ∧
        v.Regular H'.endpoint ∧ ∀ x ∈ H'.endpoint.field.core.realDomain,
          H'.value v.formula x = H.value w.formula x := by
  -- the reverse block on the start
  obtain ⟨Y₀, B₀, H₀, W₀, hret₀, hclock₀, validW₀, hch₀, kW₀, idW₀, shiftW₀, baseW₀, scaleW₀,
    slotsW₀, roomW₀, v₀, hv₀, regv₀, vW₀⟩ :=
    reverse_block_fixed (fun E => (calculus.1 E).1) V valid (n' := n) rfl depth w hw (D + 1) le_rfl
  -- the reverse Taylor polynomials of the monomials
  obtain ⟨Y₁, B₁, H₁, W₁, extra, hret₁, hclock₁, validW, hchE, hlen, hstore, _, formula, kW, idW, ⟨N, hN⟩,
    keep, dom₁, -, slotsM, roomW, v, hv, regv, vW⟩ :=
    reverse_monomials_fixed (fun E => (calculus.1 E).1) (I := H.endpoint) (n' := n) rfl depth γ
      nonneg w (e := H.endpoint.d + (D + 1)) (by omega) Y₀ B₀ H₀ W₀ validW₀ kW₀ idW₀ shiftW₀
      baseW₀ scaleW₀ roomW₀ v₀ hv₀ regv₀ vW₀ rfl r le_rfl
  have hret : W₁.retention = V.retention := hret₁.trans hret₀
  have hclock : W₁.clock = V.clock := hclock₁.trans hclock₀
  have hch : W₁.changes = V.changes ++
      (reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth).take (D + 1) ++ extra := by
    rw [hchE, hch₀]
    rfl
  have slotsW : ∀ (s : ℕ) (hs : s < D + 1), ∀ x ∈ (Y₁ 0).core.realDomain,
      (Y₁ ⟨H.endpoint.d + 1 + s, by omega⟩).value x =
        H.value ((PacketFormula.base ⟨s, hs⟩ :
          PacketFormula (D + 1) (n + 1) M K).reverseTaylor (Fin.last n) depth) x := fun s hs x hx =>
    (congrFun (keep ⟨H.endpoint.d + 1 + s, by omega⟩) x).trans (slotsW₀ s hs x (dom₁ x hx))
  have reads : W₁.earlier.ReverseList (Fin.last n) depth γ := by
    refine ⟨?_, ?_, ?_⟩
    · intro j
      refine ⟨⟨D + 1 + j.val, by dsimp only [StageHistory.endpoint] at *; omega⟩, rfl,
        fun x hx => ?_⟩
      rw [congrFun idW x]
      exact slotsW j.val j.isLt x hx
    · intro i
      refine ⟨⟨D + (D + 1) + 1 + i.val, by dsimp only [StageHistory.endpoint] at *; omega⟩, rfl,
        fun x hx => ?_⟩
      rw [congrFun idW x]
      exact slotsM i.val i.isLt x hx
    · intro i
      have count : H₀.endpoint.instructions.length = H.endpoint.instructions.length + (H.endpoint.d + 1) := by
        have whole : (reverseBlock n (H.endpoint.d + 1) H.endpoint.m H.endpoint.k depth).take (D + 1) =
            reverseBlock n (H.endpoint.d + 1) H.endpoint.m H.endpoint.k depth := List.take_of_length_le
              (by simp [reverseBlock, StageHistory.endpoint])
        rw [← W₀.expands, hch₀, empty, List.nil_append, whole, List.length_append, reverseBlock_length]
      rw [← count]
      exact formula i.val i.isLt
  obtain ⟨Y₂, B₂, H₂, S, rs, cs, hits, len, onlyStores, mapS, ⟨N₂, time⟩,
    stored, literalS, v₂, same, regular, value⟩ := H₁.endpoint.store_ordinary_list (fun E => (calculus.1 E).1)
      v regv _ le_rfl
  let W₂ := W₁.extend S
  let last := S.changes.map (Change.cast W₁.sameFlag.symm W₁.sameFree.symm)
  have lastStores : ∀ c ∈ last, c.Auxiliary := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact (onlyStores a ha).cast _ _
  have work : ∀ c ∈ extra ++ last, c.Auxiliary := by
    intro c hc
    exact (List.mem_append.mp hc).elim (hstore c) (lastStores c)
  have equality : W₂.changes = reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth ++ (extra ++ last) := by
    have whole : (reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth).take (D + 1) =
        reverseBlock n (D + 1) H.endpoint.m H.endpoint.k depth := List.take_of_length_le (by simp [reverseBlock])
    unfold W₂ last
    rw [Segment.extend_changes, hch, empty, List.nil_append, whole, List.append_assoc]
  have noChanges : W₂.shape = [] := by
    rw [Segment.shape, equality]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro q hq
    obtain ⟨c, hc, shape⟩ := List.mem_filterMap.mp hq
    rcases List.mem_append.mp hc with left | right
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp left
      cases shape
    · obtain ⟨_, _, _, rfl⟩ := (work _ right).isStore
      cases shape
  have sameInputs : H.endpoint.SameInputs H₁.endpoint := by
    refine ⟨W₁.earlier, rfl, fun x j => ?_⟩
    rw [idW]
    rfl
  have storeAll : S.earlier.StoresOrdinary := fun j => stored j j.isLt
  have literalW : (W₁.extend S).LiteralOrdinaryStart (W₁.extend S).changes.length := by
    intro j
    obtain ⟨i, hi, d, l, z, hz, at_i⟩ := literalS j j.isLt
    refine ⟨W₁.changes.length + i, ?_, d, l, z, hz, ?_⟩
    · rw [Segment.extend_changes, List.length_append, List.length_map, len]
      omega
    · rw [Segment.extend_changes, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_map, at_i, Option.map_some]
      exact congrArg some (cast_store_ordinary_opening _ _ z)
  have boundary : W₂.StoredStart :=
    Segment.StoredStart.of_last noChanges (storeAll.before W₁.earlier sameInputs) literalW
  have stable : H₁.endpoint.AnchorsKept H₂.endpoint S.earlier := by
    have plain : S.Plain := ⟨rs, cs⟩
    refine Eventually.of_forall fun i => ?_
    have h := hits.exact_hit i
    rw [plain.input, plain.index] at h
    exact h
  have length' : (extra ++ last).length = r + H₁.endpoint.n := by
    unfold last
    rw [List.length_append, hlen, List.length_map, len]
  have input' : H.endpoint.inputAt H₂.endpoint W₂.earlier = id := by
    rw [Endpoint.inputAt_trans W₁.earlier S.earlier, mapS, idW]
    rfl
  have index' (a : ℕ) : H.endpoint.indexAt H₂.endpoint W₂.earlier a = a + (N₂ + N) := by
    rw [Endpoint.indexAt_trans W₁.earlier S.earlier, Function.comp_apply, time, hN, Nat.add_assoc]
  refine ⟨_, _, H₂, W₂, extra ++ last, hret, hclock, ?_, equality, length', work, boundary,
    kW.trans stable, input', ⟨N₂ + N, index'⟩, reads.extend S.earlier, v₂, ?_, regular, ?_⟩
  · refine Segment.extend_valid W₁ S validW fun i c hc => ?_
    obtain ⟨_, _, _, rfl⟩ := (onlyStores _ (List.mem_of_getElem? hc)).isStore
    trivial
  · refine same.trans ?_
    have eq := Width.shift_heq (by dsimp [StageHistory.endpoint]; omega) rfl rfl rfl
      v (w.shift (D + 1 + r)) hv (n + 1)
    rw [← Nat.add_assoc (D + 1) r (n + 1)]
    exact eq.trans (w.shift_add _ _)
  · intro x hx
    have mem := S.earlier.inside x hx
    rw [mapS] at mem
    exact (value _ hx).trans (vW _ mem)

#print axioms store_before_thickness

end StageHistory
end Hilbert16.CleanRoom
