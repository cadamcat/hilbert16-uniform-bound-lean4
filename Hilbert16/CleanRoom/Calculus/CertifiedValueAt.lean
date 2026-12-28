import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
/-! # Comparisons of the values at certified response points

The evaluation on a shortened room uses the input, lift and rate
scales of the seed at the same physical point.
Source: `03-separation.tex:91–112,1211–1299`; `04-calculus.tex:46–77,93–122,494–537`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The current-band comparisons used in reading a packet value. -/
def CertifiedValuePointClauses {R R₀ : PacketRequest m n k b} (O : PacketTest F n b R) (lift : Bool → Fin m → Tag)
    (T : PacketTest F n b R₀) (ET : PacketEvaluation C T) (sign : Bool) (j : Fin m) (z : ℂ) :
    Prop :=
  T.input z = O.input z ∧ ET.lift = lift ∧ (∀ l : Fin m, T.path.rate l z.re = O.path.rate l z.re) ∧
    (∀ l : Fin m, T.path.referenceLog l z.re = O.path.referenceLog l z.re) ∧ z ∈ (T.geometry.room sign j).domain ∧
    T.geometry.error.value z.re ≤ 1 / 10

/-- The full certificate supplies the comparisons for the current band. -/
theorem CertifiedPointClauses.valueClauses
    {R R₀ : PacketRequest m n k b} {O : PacketTest F n b R} {lift : Bool → Fin m → Tag}
    {T : PacketTest F n b R₀} {ET : PacketEvaluation C T} {sign : Bool} {j : Fin m} {z : ℂ}
    (h : CertifiedPointClauses O lift T ET sign j z) : CertifiedValuePointClauses O lift T ET sign j z := by
  obtain ⟨input, mark, rate, logs, room, error, _⟩ := h
  exact ⟨input, mark, rate, logs, room, error⟩

/-- The selected tests read the same physical input, marks and rates
when only their request or response room changes. -/
theorem CertifiedValuePointClauses.of_same_inputs
    {R R' R₀ : PacketRequest m n k b} {O : PacketTest F n b R} {O' : PacketTest F n b R'}
    {lift lift' : Bool → Fin m → Tag} {T : PacketTest F n b R₀} {ET : PacketEvaluation C T}
    {sign : Bool} {j : Fin m} {z : ℂ}
    (h : CertifiedValuePointClauses O lift T ET sign j z)
    (same : O.SameInputs O') (marks : lift = lift') :
    CertifiedValuePointClauses O' lift' T ET sign j z := by
  obtain ⟨input, mark, rate, logs, room, error⟩ := h
  have sameInput : O.input z = O'.input z := by
    unfold PacketTest.input
    rw [same.1, same.2.2.2.2.2]
  exact ⟨input.trans sameInput, mark.trans marks,
    fun l => (rate l).trans (by unfold FreePath.rate; rw [same.2.1]),
    fun l => (logs l).trans (congrFun (congrFun same.2.1 l) z.re), room, error⟩

/-- At the same point a response reads the calibrated input, lift and
rate scales of its seed. -/
theorem FlagPacketResponse.certifiedValuePointClauses {R R₀ : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (O : FlagPacketResponse A seed) (i : ι) {T : PacketTest F n b R₀} {ET : PacketEvaluation C T}
    {sign : Bool} {j : Fin m} {z : ℂ}
    (h : CertifiedValuePointClauses (A.test i) (seed i).lift T ET sign j z) :
    CertifiedValuePointClauses (O.family.test i) (O.evaluation i).lift T ET sign j z :=
  h.of_same_inputs (O.same_inputs i) (funext fun s => funext fun l => (O.lifts i s l).symm)

#print axioms CertifiedValuePointClauses.of_same_inputs
#print axioms FlagPacketResponse.certifiedValuePointClauses

end Hilbert16.CleanRoom
