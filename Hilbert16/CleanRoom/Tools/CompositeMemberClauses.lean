import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.BoundedCompositeLayoutMaps
import Hilbert16.CleanRoom.Tools.ChainLiftJacobian
import Hilbert16.CleanRoom.Tools.CompositeJacobianAssembly
import Hilbert16.CleanRoom.Tools.CompositeLayout
import Hilbert16.CleanRoom.Tools.CompositeRecordSplit
import Hilbert16.CleanRoom.Tools.CompositeRecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.CompositeRoomAcrossAdded
import Hilbert16.CleanRoom.Tools.LateAddedAlong
import Hilbert16.CleanRoom.Tools.PlainTerminalProfile
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RoomAcross
/-! # The Jacobian and the clauses across the added free scales of a composed member

Every layout of a member of the composed family whose coordinate bijection is
that of the fixed prefix and the lift, with the exogenous block inserted, has
the Jacobian bound of the chain of the lift and the smaller member, the room
across the added free scales of the smaller member, and, when its records are
the references placed by the realization, the inverse records across the added
free scales of the smaller member. The chain of the inputs of the prefix and the
lift is differentiable at the inputs of the smaller member.
Source: `05-elimination.tex:84–98,498–499,636–653,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The inputs of the prefix after those of the lift are differentiable at the
inputs of a physical smaller member. -/
theorem Segment.chain_input_differentiable {X W' U D K Z : Endpoint source} (C : Segment X X W')
    (VV : Segment W' U D) (S : Segment D K Z) (hitsV : VV.Hits) (hitsS : S.Hits) :
    ∀ x ∈ Z.field.core.realDomain, DifferentiableAt ℝ (fun y => C.input (VV.input y)) (S.input x) := by
  intro x hx
  have h₁ := hitsS.inside hx
  have h₂ := hitsV.inside h₁
  exact ((C.input_analytic _ h₂).differentiableAt).comp _ ((VV.input_analytic _ h₁).differentiableAt)

namespace Layout

/-- Every layout of the composed member with the composite coordinate bijection
has the Jacobian bound of the chain. -/
theorem composite_member_jacobian_all {X W' U D J₁ K Z : Endpoint source} (C : Segment X X W')
    (plain : C.Plain) (hitsC : C.Hits) (dim : W'.n = X.n) (VV : Segment W' U D) (hitsV : VV.Hits)
    {q : ℕ} (Mℓ : Layout VV 0 q) {ρV : ℕ → ℝ} {ℓ : ℕ}
    (jacC : (C.plain_layout plain dim).JacobianBound id (C.plain_layout plain dim).anchor (fun _ => 1) 0)
    (jacM : Mℓ.JacobianBound id Mℓ.anchor ρV ℓ)
    (G : Segment X J₁ K) (S : Segment D K Z) (hitsQ : (G.extend S.suffix).Hits) (hitsS : S.Hits)
    (clock : (G.extend S.suffix).index = (C.index ∘ VV.index) ∘ S.index)
    (map : ∀ x ∈ Z.field.core.realDomain, (G.extend S.suffix).input x = C.input (VV.input (S.input x)))
    (oldV : ∀ j, (G.extend S.suffix).oldFree j = S.oldFree (VV.oldFree (C.oldFree j)))
    {e r r' : ℕ} (L' : Layout S e r') (η : ℕ → ℝ) (unit : ∀ᶠ t in atTop, 0 < η t ∧ η t ≤ 1)
    {c : ℝ} (hc : 0 < c) {s : ℕ} (scale : ∀ᶠ t in atTop, 0 < η t ∧ c * η t ^ s ≤ ρV (S.index t))
    {v : ℕ} (lower : L'.JacobianBound id L'.anchor η v) :
    ∀ M : Layout (G.extend S.suffix) e r,
      M.perm = (insertBijection e ((C.plain_layout plain dim).perm.trans Mℓ.perm)).trans L'.perm →
      M.JacobianBound id M.anchor η (s * ℓ + v + 0) := by
  intro M perm
  exact M.composite_jacobianBound hitsQ hitsS L' _ (fun j => VV.oldFree (C.oldFree j))
    (Layout.bounded_composite_free (C.plain_layout plain dim) Mℓ) perm oldV _ map η unit
    (ρ := ρV ∘ S.index)
    (Layout.chain_lift_jacobian C plain hitsC dim VV hitsV Mℓ M hitsQ hitsS clock jacC jacM) hc scale lower

/-- Every layout of the composed member has the room across the added free
scales of the smaller member. -/
theorem composite_member_roomAcross_all {X J₁ D K Z : Endpoint source} (G : Segment X J₁ K)
    (S : Segment D K Z) (hitsQ : (G.extend S.suffix).Hits) (hitsS : S.Hits) {e r r' : ℕ}
    (L' : Layout S e r') {ρ ρ' : ℕ → ℝ} (same : ∀ᶠ a in atTop, ρ' a = ρ a) {π : ℕ}
    (lower : L'.RoomAcrossAdded ρ' π) :
    ∀ M : Layout (G.extend S.suffix) e r, M.RoomAcrossAdded ρ π :=
  fun M => M.composite_roomAcrossAdded L' hitsQ hitsS same lower

/-- Every layout of the composed member whose records are the references placed
by the realization, with the composite coordinate bijection, has the inverse
records across the added free scales of the smaller member. -/
theorem composite_member_recordsAcross_all {X X' J J₁ I' K D Z : Endpoint source}
    {q₂ : Retention X' J} {BD : Retention D I'} {p : Retention J J₁} {out : Retention I' K}
    (later₂ : J.Earlier I') (laterD : X'.Earlier D) (new : J₁.Earlier K)
    (passive₂ : q₂.Passive) (passiveB : BD.Passive) (cnt₂ : J.n - X'.n = I'.n - D.n) (hk : J.k = I'.k)
    (freshEq : q₂.freshFree = BD.freshFree) (inputs₂ : J.KeepsFirstInputs I' later₂ (J.n - X'.n))
    (G : Segment X J₁ K) (S : Segment D K Z) (hitsQ : (G.extend S.suffix).Hits) (hitsS : S.Hits)
    (proj : ∀ z : Space (K.n + K.k), S.retention.project z = (BD.compose out).project z)
    {e r r' : ℕ} (L' : Layout S e r') {refsD : Fin r' ↪ Fin (I'.n + I'.k)}
    (refsB : ∀ c, c ∈ range refsD ↔ c ∉ range BD.position)
    (recordsD : ∀ j, L'.records j = out.position (refsD j)) {refs : Fin r ↪ Fin (J.n + J.k)}
    (readsC : ∀ x ∈ Z.field.core.realDomain,
      Retention.CompositeReads q₂ BD p out later₂ laterD new (S.atStart x))
    (Q : Fin (X.n + X.k) ≃ Fin (D.n + D.k)) {φ : Fin X.k → Fin D.k}
    (Qfree : ∀ j, Q (Fin.natAdd X.n j) = Fin.natAdd D.n (φ j))
    (Θ : Space (D.n + D.k) → Space (X.n + X.k))
    (map : ∀ x ∈ Z.field.core.realDomain, (G.extend S.suffix).input x = Θ (S.input x))
    (dΘ : ∀ x ∈ Z.field.core.realDomain, DifferentiableAt ℝ Θ (S.input x))
    {ρ ρ' : ℕ → ℝ} (same : ∀ᶠ a in atTop, ρ' a = ρ a) {π accuracy : ℕ}
    (lower : L'.RecordsAcrossAdded ρ' π accuracy) :
    ∀ M : Layout (G.extend S.suffix) e r, (∀ j, M.records j = p.position (refs j)) →
      M.perm = (insertBijection e Q).trans L'.perm → M.RecordsAcrossAdded ρ π accuracy := by
  intro M records perm
  obtain ⟨H, Pm, dH, recs⟩ := Layout.composite_records_split later₂ laterD new passive₂ passiveB cnt₂ hk
    freshEq inputs₂ S hitsS proj L' refsB recordsD M records readsC
  exact M.composite_recordsAcrossAdded L' hitsQ hitsS Q Qfree perm Θ map dΘ H dH Pm recs same lower

end Layout

#print axioms Segment.chain_input_differentiable
#print axioms Layout.composite_member_jacobian_all
#print axioms Layout.composite_member_roomAcross_all
#print axioms Layout.composite_member_recordsAcross_all

end Hilbert16.CleanRoom
