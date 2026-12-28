import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Tools.QuietPreludeWidth
/-! # The named width on a retained history

The extra stored scalar is an actual quiet instruction. Its name is
fresh, the original scalar positions are unchanged, and the same
permitted retest continues through the store's selected tail.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:636–659,870–898`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D) {sub : ℕ → ℕ}

/-- The selected scalar tuple agrees as an ordered list on one joint
real room, with the same selected reference for every retained name. -/
theorem SameStage.joint_scalar_list (same : p.SameStage sub) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
      ∀ x, dist (D.field.ordinaryInput x) D.b < r →
        dist (D.field.freeInput x) (D.field.freeInput (D.anchors.point a)) < ε →
        List.ofFn (fun i : Fin (E.d+1) => (D.slots (p.slot i)).value x) =
          List.ofFn (fun i : Fin (E.d+1) => (E.slots i).value (p.project x)) := by
  obtain ⟨r,hr,room⟩ := same.2.2.2.1
  refine ⟨r,hr,?_⟩
  filter_upwards [room] with a ha
  obtain ⟨ε,hε,compare⟩ := ha
  refine ⟨ε,hε,?_⟩
  intro x hOrd hFree
  exact congrArg (fun f : Fin (E.d+1) → ℝ => List.ofFn f)
    (funext (compare x hOrd hFree).2.2.2.2)

#print axioms SameStage.joint_scalar_list

set_option backward.isDefEq.respectTransparency false in
/-- Store an arbitrary regular width on an actual retested chart.
The resulting retention retains precisely the earlier named slots,
and their common chronology includes this quiet extra store. -/
theorem quiet_store_width_retained (same : p.Chronological sub)
    (primitive : ∃ (g : Retention E.first D.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (calculus : Packages.FormulaPacketClosure source) (v : StageWidth D) (regular : v.Regular D) :
    ∃ (Y : Fin (D.d+2) → RealPacketField D.Tag D.F D.n D.b)
      (B : PacketRegimeWitness (Y 0).core) (H : StageHistory source Y B)
      (S : Segment D D H.endpoint) (w : StageWidth H.endpoint)
      (q : Retention E H.endpoint) (clock : ℕ → ℕ),
      q.Starts clock ∧ q.Chronological clock ∧ q.sameInsertion p ∧
      (∀ i, (q.slot i).val=(p.slot i).val) ∧ Fin.last (D.d+1) ∉ range q.slot ∧
      S.Plain ∧ S.Hits ∧ S.changes=[.store v.unit] ∧ S.atStart=id ∧
      w.exponent=v.exponent ∧ w.unit=.base (Fin.last (D.d+1)) ∧ w.Regular H.endpoint ∧
      w.moderateUnit H.endpoint ∧ EqOn (w.current H.endpoint) (v.current D) H.endpoint.field.core.realDomain := by
  obtain ⟨adm,bounded,c,hc,lim⟩ := regular
  obtain ⟨ok,result,pay⟩ := (calculus.1 D).1 v.unit adm
  have pos := result.2.2.2 bounded
  obtain ⟨can,_⟩ := pay pos
  let H := D.history.absorb v.unit adm ok pos can
  let S := D.history.storeSegment v.unit adm ok pos can
  let w : StageWidth H.endpoint := ⟨v.exponent,v.strict,.base (Fin.last (D.d+1))⟩
  let q := p.storeRight v.unit adm ok pos can
  let clock := sub ∘ storeClock v.unit ok can
  have starts : q.Starts clock := p.storeRight_starts_of_retested v.unit adm ok pos can same primitive
  have chron : q.Chronological clock := p.storeRight_chronological v.unit adm ok pos can same
  have ins : q.sameInsertion p := ⟨HEq.rfl,HEq.rfl,same.2.1,rfl⟩
  have fresh : Fin.last (D.d+1) ∉ range q.slot := by
    rintro ⟨i,eq⟩
    have val := congrArg Fin.val eq
    change (p.slot i).val=D.d+1 at val
    have bound := (p.slot i).isLt
    omega
  obtain ⟨plain,hits,steps,input,exp,named,reg,read⟩ :=
    D.quiet_store_width_unit_of_paid v ⟨adm,bounded,c,hc,lim⟩ adm ok pos can
  exact ⟨_,_,H,S,w,q,clock,starts,chron,ins,fun _ => rfl,fresh,plain,hits,steps,input,exp,named,reg,
    H.endpoint.named_width_moderate w (Fin.last (D.d+1)) named,read⟩

#print axioms quiet_store_width_retained

end Hilbert16.CleanRoom.Retention
