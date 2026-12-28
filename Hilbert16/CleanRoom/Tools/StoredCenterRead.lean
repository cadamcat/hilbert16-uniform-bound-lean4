import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterTerms
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Direction
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RegularCenterField
/-! # The regular scalar bound from the actual stored center sum

The center's normalized scalar is an earlier calculated slot.
Its even sum is stored before the regular derivative replacement.
Selections and reference corrections preserve the calculated
functions, so the actual lower section reads the very same sum.
Source: `05-elimination.tex:733–748,870–898`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {W J Y : Endpoint source} {i : Fin (J.d+1)} {parent l p : ℕ}

/-- The actual normalized slot and its bound from the retained
center sum at the zero-section inputs. -/
def RegularCenterRead (W J : Endpoint source) (parent : ℕ) (i : Fin (J.d+1)) (l : ℕ)
    (sec : SectionOf W J) : Prop :=
    ∃ (f : Fin (W.d+1)) (p : ℕ), 1 < p ∧ 0 < l ∧
      (∀ q : ℕ, 1 ≤ q → q ≤ p → q ∣ l) ∧
      Reached source fun Y => ∃ (z : Fin Y.n) (start : Y.Earlier W),
        Y.NormalizedDirection parent z p ∧ f.val = Y.d ∧
        (∀ x ∈ W.field.core.realDomain, (W.slots f).value x =
          (Y.slots (Fin.last Y.d)).value (Y.inputAt W start x)) ∧
        ∀ x ∈ J.field.core.realDomain, ∀ (ρ : ℝ) (M : ℕ),
          0 ≤ ρ → (J.slots i).value x ≤ ρ ^ (M*(2*l)) →
          |(W.slots f).value (W.inputAt J sec.2.2.2.1 x)| ≤ ρ ^ (M*p)

set_option backward.isDefEq.respectTransparency false in
/-- The literal earlier store of the center sum suffices, even if
reference corrections follow the regular derivative replacement. -/
theorem regular_center_read_of_store (sec : SectionOf W J) (start : Y.Earlier W)
    (z : Fin Y.n) (normal : Y.NormalizedDirection parent z p) (hp : 1<p) (hl : 0<l)
    (multiple : ∀ q : ℕ, 1≤q → q≤p → q∣l) (slot : i.val=Y.d+1)
    (stored : J.instructions[Y.instructions.length]? = some (.absorb
      ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1)))) :
    RegularCenterRead W J parent i l sec := by
  let f := Fin.castLE (Nat.succ_le_succ start.d_le) (Fin.last Y.d)
  let sum := (PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1)
  refine ⟨f,p,hp,hl,multiple,Y.reached _ ⟨z,start,normal,rfl,?_,?_⟩⟩
  · intro x hx
    exact start.slot _ _ rfl x hx
  · intro x hx ρ M nonneg bound
    let prior := start.trans sec.2.2.2.1
    have center := prior.stored sum stored i slot x hx
    rw [center] at bound
    have estimate := PacketFormula.derivative_le_of_coarse (.base (Fin.last Y.d)) z multiple hl 0 (by omega)
      (Y.inputAt J prior x) nonneg M bound
    have map := congrFun (Endpoint.inputAt_trans start sec.2.2.2.1) x
    simp only [Function.comp_apply] at map
    rw [start.slot _ f rfl _ (sec.2.2.2.1.inside _ hx),← map]
    simpa only [List.replicate_zero,ambientJet,PacketFormula.eval,Nat.sub_zero] using estimate

/-- The original immediate derivative-center receipt supplies the
same retained center reading. -/
theorem DerivativeCenter.regular_read (h : W.DerivativeCenter J parent i l) (sec : SectionOf W J) :
    RegularCenterRead W J parent i l sec := h.regular_slot_bound sec

#print axioms regular_center_read_of_store
#print axioms DerivativeCenter.regular_read

end Hilbert16.CleanRoom.Endpoint
