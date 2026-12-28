import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RegimeTransfer
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.RestrictionTube
import Hilbert16.CleanRoom.Tools.RoomSteps
import Hilbert16.CleanRoom.Transport
/-! # The added free room through a finite history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T Tag : Type} {m₀ n₀ k₀ m n k l d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {c : Space l}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Y : Fin (d+1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

theorem Move.ordinary_base (M : Move b c) : M.ordinary c = b := by
  cases M with
  | affine b c L => exact affineOrdinaryMap_base _ _ _
  | passive b r u h =>
    funext j
    simp [Move.ordinary,passiveOrdinaryProjection,coordinateSelector_apply]
  | «section» n =>
    funext j
    induction j using Fin.lastCases <;> simp [Move.ordinary]

/-- Every old free input remains admitted under a calculated ordinary
move, as is verified at the new ordinary base. -/
theorem Move.freeDomain_subset (M : Move b c) (ok : (M.calculate Y).isSome) :
    (Y 0).core.freeDomain ⊆ (M.slots Y ok 0).core.freeDomain := by
  intro v hv
  let x : Space (l+k) := Fin.append c v
  have ordinary : packetOrdinaryInput (n := n) (k := k) (M.input k x) = b := by
    have same : packetOrdinaryInput (n := n) (k := k) (M.input k x) =
        M.ordinary (packetOrdinaryInput x) := by
      cases M with
      | affine b c L => exact funext (affinePacketInput_ordinary b c L x)
      | passive => funext j; simp [Move.input,Move.ordinary,packetOrdinaryInput,passiveInputProjection,
                                  passiveInputIndex,passiveOrdinaryProjection,coordinateSelector_apply]
      | «section» => funext j; simp [Move.input,Move.ordinary,Move.insert,packetOrdinaryInput]; rfl
    rw [same,show packetOrdinaryInput x = c from funext fun _ => Fin.append_left _ _ _,M.ordinary_base]
  have free : packetFreeInput (n := n) (k := k) (M.input k x) = v := by
    funext j
    exact (move_free M x j).trans (Fin.append_right _ _ _)
  have oldInside : M.input k x ∈ (Y 0).core.realDomain := by
    apply ((Y 0).core.real_domain_product _).mpr
    constructor
    · change packetOrdinaryInput (M.input k x) ∈ (Y 0).core.ordinaryDomain
      rw [ordinary]
      exact (Y 0).core.ordinary_contains
    · change packetFreeInput (M.input k x) ∈ (Y 0).core.freeDomain
      rwa [free]
  have inside : x ∈ (M.slots Y ok 0).core.realDomain :=
    (((M.calculate Y).get ok).property.2 0).2.1 x |>.mpr oldInside
  exact (show packetFreeInput x = v from funext fun _ => Fin.append_right _ _ _) ▸
    (((M.slots Y ok 0).core.real_domain_product _).mp inside).2

/-- All ordinary moves preserve the tube in the added free inputs. -/
theorem TubeKept.move (M : Move b c) (ok : (M.calculate Y).isSome)
    {J : Set (Space k)} {old : Space k → Prop} (h : TubeKept J old (Y 0).core) :
    TubeKept J old (M.slots Y ok 0).core := by
  refine h.step (fun _ x => x) (fun W => ?_) (fun _ _ => Eventually.of_forall fun _ v hv _ _ => M.freeDomain_subset ok hv)
  obtain ⟨s,hs,V,eq⟩ := regimeAt_of_free W (Y 0).core (M.input k ∘ W.point)
    (fun a => (M.actual Y ok 0 (W.admissible a)).1)
    ((move_continuous M).comp (tendsto_comap_iff.mpr W.ordinary_converges))
    (fun a j => move_free M _ j)
  exact ⟨s,V,hs,fun a j => by rw [eq]; exact move_free M _ j⟩

/-- A cofinal packet restriction, including the narrowed result of a
formula store, preserves every bounded tube in the original free room. -/
theorem TubeKept.restriction {C K : PacketCore Tag F n b} (r : PacketRestriction C K)
    {J : Set (Space k)} {old : Space k → Prop} (h : TubeKept J old C) : TubeKept J old K := by
  refine h.step (fun _ x => x) (fun W => ?_)
    (fun V e => (restriction_keeps_tube r V e).mono fun _ kept v hv near _ => kept v hv near)
  obtain ⟨s,hs,V,eq⟩ := regimeAt_of_free W C W.point
    (fun a => r.real_subset (W.admissible a)) W.ordinary_converges (fun _ _ => rfl)
  exact ⟨s,V,hs,fun a i => by rw [eq]; rfl⟩

namespace StageChain

variable {free : Fin k₀ ↪o Fin k}

/-- The free room at the initial chart of a finite calculation. -/
def initialFreeDomain : {Tag : Type} → {n d : ℕ} → {b : Space n} →
    {Y : Fin (d+1) → RealPacketField Tag F n b} → {B : PacketRegimeWitness (Y 0).core} →
    StageChain source free Y B → Set (Space k)
  | _,_,_,_,_,_,.start (X := X) _ _ => X.core.freeDomain
  | _,_,_,_,_,_,.absorb H _ _ _ _ _ _ => H.initialFreeDomain
  | _,_,_,_,_,_,.move H _ _ _ => H.initialFreeDomain
  | _,_,_,_,_,_,.implicit H _ _ _ _ _ _ _ => H.initialFreeDomain
  | _,_,_,_,_,_,.adjust H _ _ _ _ => H.initialFreeDomain
  | _,_,_,_,_,_,.narrow H _ _ _ _ => H.initialFreeDomain
  | _,_,_,_,_,_,.subsequence H _ _ => H.initialFreeDomain

/-- Every explicit cut admits the free inputs selected by the old
chart. This is the compatibility of the explicit cut, independently
of automatic cofinal restrictions made by the stored formulae. -/
def cutsAdmit (old : Space k → Prop) : {Tag : Type} → {n d : ℕ} → {b : Space n} →
    {Y : Fin (d+1) → RealPacketField Tag F n b} → {B : PacketRegimeWitness (Y 0).core} →
    StageChain source free Y B → Prop
  | _,_,_,_,_,_,.start _ _ => True
  | _,_,_,_,_,_,.absorb H _ _ _ _ _ _ => cutsAdmit old H
  | _,_,_,_,_,_,.move H _ _ _ => cutsAdmit old H
  | _,_,_,_,_,_,.implicit H _ _ _ _ _ _ _ => cutsAdmit old H
  | _,_,_,_,_,_,.adjust H _ _ _ _ => cutsAdmit old H
  | _,_,_,_,_,_,.narrow (Y := Y) H _ W _ _ => cutsAdmit old H ∧
      ∀ v ∈ (Y 0).core.freeDomain, old v → v ∈ W
  | _,_,_,_,_,_,.subsequence H _ _ => cutsAdmit old H

/-- The tube of added free inputs survives every step of the actual
finite history, provided that explicit cuts admit the retained old
free inputs. The centers used here may be corrected regimes. -/
theorem tubeKept (H : StageChain source free Y B) (old : Space k → Prop)
    (cuts : H.cutsAdmit old) :
    TubeKept H.initialFreeDomain old (Y 0).core := by
  induction H with
  | start O h => exact TubeKept.start _ old
  | @absorb _ _ _ _ Y B H r f adm ok pos can ih =>
    exact (ih cuts).restriction (Stage.store_restriction Y B f ok r can)
  | move H M ok points ih => exact TubeKept.move M ok (ih cuts)
  | @implicit Tag n d q b u Y B H idx r reg ok s strict along ih =>
    exact TubeKept.solve ((Stage.solveWithRaws Y B idx r reg).get ok) (ih cuts) (fun _ x => x)
  | adjust H offset small fixed ok ih => exact ih cuts
  | narrow H U W cut points ih =>
    exact tube_after_narrow U W cut (ih cuts.1) (fun _ x => x) cuts.2
  | subsequence H s strict ih => exact ih cuts

end StageChain

#print axioms Move.freeDomain_subset
#print axioms TubeKept.move
#print axioms TubeKept.restriction
#print axioms StageChain.tubeKept

end Hilbert16.CleanRoom
