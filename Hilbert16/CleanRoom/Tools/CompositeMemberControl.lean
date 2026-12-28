import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundaryLists
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ComposedLayout
import Hilbert16.CleanRoom.Tools.CompositeControlled
import Hilbert16.CleanRoom.Tools.CompositeLayout
import Hilbert16.CleanRoom.Tools.CompositeMemberLayout
import Hilbert16.CleanRoom.Tools.CompositeMemberReads
import Hilbert16.CleanRoom.Tools.CompositeProfile
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.Tools.StoredRecordReads
import Hilbert16.CleanRoom.Tools.TraceAnyLift
import Hilbert16.CleanRoom.UniformPrefixPowers
import Hilbert16.Retest.PrefixSupport
/-! # The layout, regularity and control of a member of the composed family

A member of the composed family replays the composed start on its realization
and then follows a member of the smaller family. Its layout is the one read
through the bijection of the fixed prefix with the exogenous block inserted.
It is regular when the member is physical, has no section, admissible changes,
as many promotions as records and an invertible square at the anchors; the last
follows from its Jacobian bound. It is controlled by the fixed profile of the
composed family once it reads its added ordinary inputs boundedly at its
boundaries, the generators of each such layout are moderate, and it has its Jacobian bound and the
room and inverse records across the added free scales.
Source: `05-elimination.tex:84–98,334–381,403–435,598–605,636–673,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Layout

set_option maxHeartbeats 4000000 in
/-- The member of the composed family has a layout which is regular and
controlled by the fixed profile of the composed family with record accuracy. -/
theorem composite_member_control (calculus : Packages.FormulaPacketClosure source)
    {X J I' D J₁ K Z : Endpoint source}
    (R : Segment X J I') {r : ℕ} (refs : Fin r ↪ Fin (J.n + J.k))
    (hrefs : ∀ j, j ∈ range refs ↔ j ∉ range R.retention.position)
    {p : Retention J J₁} {out : Retention I' K} (same : out.sameInsertion p) (passOut : out.Passive)
    (hk₀ : J.k = I'.k)
    (G : Segment X J₁ K) (ret : G.retention = R.retention.compose p)
    (keeps : ∀ c ∈ G.changes, c.KeepsAdded (J₁.n - J.n) p.free)
    (S : Segment D K Z) {e r' : ℕ} (L' : Layout S e r')
    (exo' : ∀ j, j ∈ range L'.exogenous ↔ j ∉ range out.position)
    (Q : Fin (X.n + X.k) ≃ Fin (D.n + D.k)) (φ : Fin X.k → Fin D.k)
    (Qfree : ∀ j, Q (Fin.natAdd X.n j) = Fin.natAdd D.n (φ j))
    (oldFree : ∀ j, (G.extend S.suffix).oldFree j = S.oldFree (φ j))
    -- the member as a calculation
    (hits : (G.extend S.suffix).Hits) (full : (G.extend S.suffix).noRestriction)
    (valid : ∀ i c, (G.extend S.suffix).changes[i]? = some c → (G.extend S.suffix).validChange i c)
    (count : r = ((G.extend S.suffix).changes.filter Change.isPromotion).length)
    (reads : (G.extend S.suffix).BoundaryReads)
    -- the scale of the member and the fixed profile
    (ρ : ℕ → ℝ) (lim : Tendsto ((G.extend S.suffix).hitScale ρ) atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < (G.extend S.suffix).hitScale ρ i ∧ (G.extend S.suffix).hitScale ρ i ≤ 1)
    (H : PrefixData K) (order loss π : ℕ) (one : 1 ≤ order)
    (nonempty : 0 < (G.compositeProfile H (List.ofFn fun j => p.position (refs j))).shape.length)
    {powers : Powers}
    (family : ∀ {Z' : Endpoint source} (S' : Segment K K Z') {e' r'' : ℕ}
      (M : Layout (G.extend S') e' r'') (ρ' : ℕ → ℝ) (precision : ℕ),
      (G.extend S').Hits →
      Tendsto ((G.extend S').hitScale ρ') atTop (𝓝 0) →
      (∀ᶠ i in atTop, 0 < (G.extend S').hitScale ρ' i ∧ (G.extend S').hitScale ρ' i ≤ 1) →
      H.agrees S' → (G.extend S').noRestriction →
      (G.extend S').GeneratorsAt Z' ρ' (G.compositeProfile H (List.ofFn fun j => p.position (refs j))) →
      List.ofFn M.records = List.ofFn (fun j => p.position (refs j)) →
      List.ofFn M.exogenous = placeOrder (H.exogenousOrder H.shape.length) →
      (G.extend S').BoundaryReads →
      M.JacobianBound id M.anchor ((G.extend S').hitScale ρ') loss →
      (∀ i c, (G.extend S').changes[i]? = some c → (G.extend S').validChange i c) →
      M.RoomAcrossAdded ((G.extend S').hitScale ρ') π →
      M.RecordsAcrossAdded ((G.extend S').hitScale ρ') π precision →
      M.Controlled (((G.compositeProfile H (List.ofFn fun j => p.position (refs j))).ordered
        G.retention).withPowers powers) ρ' order (some precision))
    (agreeS : H.agrees S.suffix)
    (gens : ∀ L : Layout (G.extend S.suffix) e r, (∀ j, L.records j = p.position (refs j)) →
      (∀ j, j ∈ range L.exogenous ↔ j ∉ range p.position) →
      (G.extend S.suffix).GeneratorsAt Z ρ (G.compositeProfile H (List.ofFn fun j => p.position (refs j))))
    (orderS : List.ofFn L'.exogenous = H.exogenousOrder H.shape.length)
    -- the per-layout clauses, for every layout with the composite permutation
    (precision : ℕ)
    (jacobian : ∀ M : Layout (G.extend S.suffix) e r, M.perm = (insertBijection e Q).trans L'.perm →
      M.JacobianBound id M.anchor ((G.extend S.suffix).hitScale ρ) loss)
    (roomAcross : ∀ M : Layout (G.extend S.suffix) e r, M.perm = (insertBijection e Q).trans L'.perm →
      M.RoomAcrossAdded ((G.extend S.suffix).hitScale ρ) π)
    (recordsAcross : ∀ M : Layout (G.extend S.suffix) e r, (∀ j, M.records j = p.position (refs j)) →
      M.perm = (insertBijection e Q).trans L'.perm →
      M.RecordsAcrossAdded ((G.extend S.suffix).hitScale ρ) π precision) :
    ∃ L : Layout (G.extend S.suffix) e r, (∀ j, L.records j = p.position (refs j)) ∧
      (∀ j, j ∈ range L.exogenous ↔ j ∉ range p.position) ∧
      L.perm = (insertBijection e Q).trans L'.perm ∧
      (∀ j, InputPlace.ofIndex (L.exogenous j) = InputPlace.ofIndex (L'.exogenous j)) ∧
      L.Regular ∧
      L.Controlled (((G.compositeProfile H (List.ofFn fun j => p.position (refs j))).ordered
        G.retention).withPowers powers) ρ order (some precision) := by
  -- the bounded records at the end from the readings at the last boundary
  have bounded : ∀ i j, p.position (refs i) = Fin.castAdd J₁.k j →
      (G.extend S.suffix).boundedOutput (p.position (refs i)) := by
    intro i j eq
    have fresh : Fin.castAdd J₁.k j ∉ range (G.extend S.suffix).retention.position := by
      rintro ⟨y, hy⟩
      change G.retention.position y = _ at hy
      rw [ret, Retention.compose_position, Function.comp_apply, ← eq] at hy
      exact (hrefs (refs i)).mp ⟨i, rfl⟩ ⟨y, p.position_injective hy⟩
    rw [eq]
    exact (G.extend S.suffix).boundedOutput_of_last _ (reads _ le_rfl j fresh)
  obtain ⟨L, records, exo, perm, place⟩ :=
    Layout.composite_member R refs hrefs same passOut hk₀ G ret keeps S L' exo' Q φ Qfree oldFree bounded
  have jac := jacobian L perm
  have regular : L.Regular := by
    obtain ⟨_, _, ev⟩ := jac
    refine ⟨hits, full, valid, count.trans ?_, ev.mono fun _ h => h.1⟩
    apply congrArg List.length
    apply List.filter_congr
    intro c _
    cases c <;> rfl
  refine ⟨L, records, exo, perm, place, regular, ?_⟩
  refine family S.suffix L ρ precision hits lim unit agreeS full (gens L records exo) ?_ ?_ reads jac valid
    (roomAcross L perm) (recordsAcross L records perm)
  · exact congrArg List.ofFn (funext records)
  · exact Segment.compositeProfile_exogenous_last H L L' place orderS

end Layout

#print axioms Layout.composite_member_control

end Hilbert16.CleanRoom
