import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionSelected
import Hilbert16.CleanRoom.PromotionStores
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.Retest.PrefixSupport
/-! # Opening a promotion after the reverse polynomials

Select the prescribed reference indices, keep all stored reverse
polynomials and ordinary inputs, and append the admissible promotion
at the same position in the actual list.
Source: `05-elimination.tex:103–117,233–281,319–332,354–372`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m k n M K D l r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X : Endpoint source}
  {G : FlagSignature M K} {c : Space l}
  {Y : Fin (D + 1) → RealPacketField Tag G (l + 1) (Fin.append c (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

set_option maxHeartbeats 1500000 in
theorem opening_promotion (calculus : Packages.FormulaPacketClosure source)
    (V : Segment X H.endpoint H.endpoint) (empty : V.changes = [])
    (depth : ℕ) (p : Promotion l M K) (hp : Width.Regular H.endpoint (p.width (d := D + 1)))
    (unused : p.directSlot ∉ range V.retention.position)
    (chain : ResidualChain p V.retention H.endpoint p.width p.directSlot True)
    (test : LogSensitivity H.endpoint p.width p.directSlot (Fin.castAdd K (Fin.last l)) 1)
    (pick : ℕ → ℕ) (strict : StrictMono pick)
    (γ : Fin r → Space M) (nonneg : ∀ i, 0 ≤ exponentOfCoordinates M (γ i)) :
    ∃ (T' : Type) (d' : ℕ) (Y' : Fin (d' + 1) → RealPacketField T' G l c)
      (B' : PacketRegimeWitness (Y' 0).core) (G' : StageHistory source Y' B')
      (W : Segment X H.endpoint G'.endpoint) (extra : List (Change M K)) (time : ℕ → ℕ),
      W.retention = V.retention ∧ W.clock = V.clock ∧
      W.changes = reverseBlock l (D + 1) M K depth ++ extra ++
        [.select, .promotion (D + 1 + (D + 1 + (r + (l + 1)))) c p none] ∧
      extra.length = r + (l + 1) ∧
      (∀ a ∈ extra, a.Auxiliary) ∧
      W.StoredStart ∧ (∀ i a, W.changes[i]? = some a → W.validChange i a) ∧
      StrictMono time ∧ (∀ i, H.endpoint.indexAt G'.endpoint W.earlier i = pick (time i)) ∧
      W.earlier.ReverseList (Fin.last l) depth γ ∧
      (∀ x, eraseGraphState (q := 1) (W.atStart x) = x) ∧
      (∀ x ∈ G'.endpoint.field.core.realDomain,
        W.atStart x (Fin.castAdd K (Fin.last l)) =
          H.value p.width.formula (W.atStart x) * lateralSign p.sign) ∧
      ∀ᶠ i in atTop, B'.point i = eraseGraphState (q := 1) (B.point (pick (time i))) := by
  obtain ⟨Z, B₀, H₀, W, extra, t, ret, clk, changes, len, stores, stored, anchors,
    read, ht, idx, rev⟩ := H.promotion_stores calculus V empty depth p hp pick strict γ nonneg
  have valid : ∀ i a, W.changes[i]? = some a → W.validChange i a := by
    intro i a ha
    have mem := List.mem_of_getElem? ha
    rw [changes] at mem
    rcases List.mem_append.mp mem with left | right
    · rcases List.mem_append.mp left with first | second
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp first
        trivial
      obtain ⟨_, _, _, rfl⟩ := (stores _ second).isStore
      trivial
    obtain rfl := List.mem_singleton.mp right
    trivial
  have noChanges : W.changes.filterMap Change.shape = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun s hs => ?_
    obtain ⟨a, mem, eq⟩ := List.mem_filterMap.mp hs
    rw [changes] at mem
    rcases List.mem_append.mp mem with left | right
    · rcases List.mem_append.mp left with first | second
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp first
        cases eq
      obtain ⟨_, _, _, rfl⟩ := (stores _ second).isStore
      cases eq
    obtain rfl := List.mem_singleton.mp right
    cases eq
  rw [← ret] at unused chain
  obtain ⟨T', Y', B', G', S, _, _, entry, valid', erase, eq, sample⟩ :=
    H.promotion_selected H₀ calculus W noChanges valid read anchors unused chain test
  let time := t ∘ H₀.endpoint.indexAt G'.endpoint S.earlier
  have clock (i) : H.endpoint.indexAt G'.endpoint (W.extend S).earlier i = pick (time i) :=
    (congrFun (Endpoint.indexAt_trans W.earlier S.earlier) i).trans (idx _)
  refine ⟨T', _, Y', B', G', W.extend S, extra, time, ret, clk, ?_, len, stores, stored.extend S,
    valid', ht.comp (Endpoint.indexAt_strictMono S.earlier), clock, rev.extend S.earlier, erase, eq, ?_⟩
  · rw [W.extend_changes, changes, entry]
    have count : D + (D + 1) + r + (l + 1) + 1 = D + 1 + (D + 1 + (r + (l + 1))) := by omega
    change (reverseBlock l (D + 1) M K depth ++ extra ++ [.select]) ++
      [Change.promotion (D + (D + 1) + r + (l + 1) + 1) c p none] = _
    rw [List.append_assoc, count]
    rfl
  · filter_upwards [sample] with i hi
    rw [hi, clock]

#print axioms opening_promotion

end Hilbert16.CleanRoom.StageHistory
