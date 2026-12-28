import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Exact retained states of continuing packet paths

Source: 03-separation.tex:91–112,1211–1287,1335–1374; 04-calculus.tex:34–42.
-/

noncomputable section

namespace Hilbert16.PackageProofs.ZeroRootTargetFamilies

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- A state changes only the finite request backstep and admissible test
metadata. Its actual functions, lifted evaluations and old joins remain
those of one existing history. The new bounds are actual supplied data.
Source: 03-separation.tex:91–112,1211–1287,1335–1374;
04-calculus.tex:34–42. -/
structure RetainedPacketState
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C}
    (V : PacketPathSupply C D) (history : V.History) where
  backstep : ℝ
  backstep_increases : (V.state history).request.backstep ≤ backstep
  state : PacketPathState C
  request : state.request =
    (V.state history).request.withBackstep backstep backstep_increases
  extension : LaterRequestExtension (V.state history).request state.request
  same_path : SamePacketPath ((V.state history).family.test ()) (state.family.test ())
  anchor : ((V.state history).family.test ()).workingAnchor ≤ (state.family.test ()).workingAnchor
  lifts : (state.evaluation ()).lift = ((V.state history).evaluation ()).lift
  epsilon : (state.family.test ()).geometry.epsilon =
    ((V.state history).family.test ()).geometry.epsilon
  /-- Later starts keep the original join-identity range available. -/
  start : ((V.state history).family.test ()).geometry.commonStart ≤
    (state.family.test ()).geometry.commonStart := by exact le_rfl
  good : ∀ sign j, ((state.family.test ()).geometry.room sign j).good =
    (((V.state history).family.test ()).geometry.room sign j).good
  /-- The old collars beyond the new start are collars of the retained state.
  Source: 03-separation.tex:106–112,147–148. -/
  collars : ∀ sign j z,
    z ∈ (((V.state history).family.test ()).geometry.room sign j).collar →
      ((state.family.test ()).geometry.room sign j).start < z.re →
        z ∈ ((state.family.test ()).geometry.room sign j).collar

theorem packetRequest_withBackstep_self {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) (hle : R.backstep ≤ R.backstep) :
    R = R.withBackstep R.backstep hle := by
  cases R
  rfl

theorem laterRequestExtension_refl {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) : LaterRequestExtension R R := by
  refine ⟨⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, fun _ h => h,
    le_rfl, fun _ => le_rfl, fun t h => h, Finset.Subset.rfl, le_rfl,
    le_rfl, le_rfl, fun _ h => h, fun _ h => h, fun _ h => h⟩, fun _ _ => le_rfl,
    fun _ h => h, le_rfl, le_rfl, ?_, fun _ ht _ => ht⟩
  intro r h1 h2
  exact (h2 h1).elim

theorem samePacketPath_refl {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) :
    SamePacketPath T T :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Keep the original state and its backstep. withBackstep at the same
value is the original request (proof irrelevance); LaterRequestExtension
is reflexive componentwise, including the impossible new-normalization
case. Every retained function, lift and join equality is reflexive.
Source: 03-separation.tex:91–112;04-calculus.tex:34–42. -/
theorem identity_retained_packet_state
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C}
    (V : PacketPathSupply C D) (h : V.History) :
    ∃ S : RetainedPacketState V h, S.state = V.state h := by
  refine ⟨{
    backstep := (V.state h).request.backstep
    backstep_increases := le_rfl
    state := V.state h
    request := packetRequest_withBackstep_self (V.state h).request le_rfl
    extension := laterRequestExtension_refl (V.state h).request
    same_path := samePacketPath_refl _
    anchor := le_rfl
    lifts := rfl
    epsilon := rfl
    good := fun _ _ => rfl
    collars := fun _ _ _ hz _ => hz
  }, rfl⟩


end Hilbert16.PackageProofs.ZeroRootTargetFamilies
