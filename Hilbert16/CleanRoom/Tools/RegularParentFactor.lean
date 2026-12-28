import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HitLogPullback
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.OpeningComparison
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RegularCenterField
import Hilbert16.CleanRoom.Tools.UnboundedAxisRead
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained parent factor on the regular derivative chart

The normalized directional field was stored by division by the
parent's leading monomial. The ordinary affine and regular changes
retain all earlier scalar and monomial readings. Thus the original
parent field on the regular chart factors by a nonnegative monomial
and the actual normalized scalar. Source: `05-elimination.tex:691–705,
731–748,870–898`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y W : Endpoint source} {parent depth : ℕ} {z : Fin Y.n}

set_option backward.isDefEq.respectTransparency false in
/-- The factor of the retained parent field is the monomial used in
the actual first normalization, read in the current regular chart. -/
theorem NormalizedDirection.retained_parent_factor (normal : Y.NormalizedDirection parent z depth)
    (start : Y.Earlier W) (f i : Fin (W.d+1)) (slot : f.val = Y.d) (old : i.val = parent) :
    ∃ γ : Space W.m, 0 ≤ exponentOfCoordinates W.m γ ∧
      ∀ x ∈ W.field.core.realDomain, (W.slots i).value x = monomialValue W.field γ x * (W.slots f).value x := by
  obtain ⟨Tag,M,K,N,d,G,c,fields,anchors,H,earlier,count,j,nz,a,L,idx,steps⟩ := normal.1
  let X := H.endpoint
  let prior := earlier.trans start
  let ν := exponentCoordinates X.m (X.firstExponent j nz)
  have nn : 0 ≤ exponentOfCoordinates X.m ν := by
    rw [exponentOfCoordinates_coordinates]
    exact X.first_nonnegative j nz
  let hm : X.m = W.m := prior.current.choose.symm
  let γ : Space W.m := fun j => ν (Fin.cast hm.symm j)
  refine ⟨γ,exponent_nonnegative_cast hm ν nn,?_⟩
  have hRead : Y.instructions[X.instructions.length]? = some (.absorb (X.division j nz)) := by
    rw [steps,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  intro x hx
  have atY := start.inside _ hx
  have normRead := earlier.stored (X.division j nz) hRead (Fin.last Y.d) (by exact count) (Y.inputAt W start x) atY
  have map := congrFun (Endpoint.inputAt_trans earlier start) x
  simp only [Function.comp_apply] at map
  have mono := prior.read_monomial hm.symm γ x hx
  have oldEq : γ ∘ Fin.cast hm = ν := by funext l; simp [γ,Function.comp_apply]
  rw [oldEq] at mono
  rw [prior.slot j i (old.trans idx.symm) x hx,start.slot (Fin.last Y.d) f slot x hx,normRead,← map,← mono,X.division_value]
  change (X.slots j).value (X.inputAt W prior x) =
    X.field.monomial (X.firstExponent j nz) (X.inputAt W prior x) *
      ((X.slots j).value (X.inputAt W prior x) / X.field.monomial (X.firstExponent j nz) (X.inputAt W prior x))
  rw [← mul_div_assoc]
  exact (mul_div_cancel_left₀ _ (Real.exp_ne_zero _)).symm

#print axioms NormalizedDirection.retained_parent_factor

end Hilbert16.CleanRoom.Endpoint
