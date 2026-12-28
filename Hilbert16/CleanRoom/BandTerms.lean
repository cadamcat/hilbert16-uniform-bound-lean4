import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RawTerms
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Current scales on two corresponding determinations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} {sign : Bool} {j : Fin m}
  {x : ComplexSpace (n + k)} {a c : T}

namespace BandAgreement

/-- All the transferred scales can be evaluated together on one
common neighborhood. Keep the actual background representatives
as well as the logarithms when building this room.
Source: `04-calculus.tex:95–109,141–158,315–354`. -/
theorem room (h : BandAgreement C sign j.castSucc x a c)
    (R : CurrentRoom C sign j) (inside : x ∈ R.domain) (mark : R.lift = a) :
    ∃ S : CurrentRoom C sign j, x ∈ S.domain ∧ S.lift = c ∧
      ∀ᶠ y in 𝓝 x, ∀ i, R.scaleValue i y = S.scaleValue i y := by
  subst a
  have logs (i) := (h j rfl i).2 (R.logarithmAt x inside i)
  have bases (i) := (h j rfl i).1 (R.backgroundAt x inside i)
  let S : CurrentRoom C sign j :=
    ⟨c,fun i => (logs i).choose.representative,fun i => (bases i).choose.representative,
      fun i => (logs i).choose.same_lift,fun i => (bases i).choose.same_lift⟩
  refine ⟨S, (S.mem_domain x).mpr ⟨fun i => (logs i).choose.contains,
    fun i => (bases i).choose.contains⟩, rfl, Filter.eventually_all.mpr ?_⟩
  intro i
  filter_upwards [(logs i).choose_spec] with y hy
  exact congrArg Complex.exp hy

theorem scale (h : BandAgreement C sign j.castSucc x a c) (i : Fin m) :
    Transfers (bandScale C sign j i) x a c := by
  intro r
  obtain ⟨s,hs,tag,same⟩ := h.room r.representative r.contains r.same_lift
  exact ⟨⟨s,hs,tag⟩,same.mono fun _ hy => hy i⟩

theorem monomial (h : BandAgreement C sign j.castSucc x a c) (γ : Space m) :
    Transfers (bandMonomial C sign j γ) x a c := by
  intro r
  obtain ⟨s,hs,tag,same⟩ := h.room r.representative r.contains r.same_lift
  refine ⟨⟨s,hs,tag⟩,?_⟩
  filter_upwards [same] with y hy
  apply congrArg Complex.exp
  apply congrArg Neg.neg
  exact Finset.sum_congr rfl fun i _ => congrArg ((γ i : ℂ) * ·) (hy i)

/-- The logarithmic derivative is computed from the transferred
scale germ, including in an independent free direction.
Source: `04-calculus.tex:356–390`. -/
theorem owning (h : BandAgreement C sign j.castSucc x a c)
    (slot : ComplexDerivativeSlot (n+k)) :
    Transfers (owningDerivativeFunction C sign j slot) x a c := by
  intro r
  obtain ⟨s,hs,tag,same⟩ := h.room r.representative r.contains r.same_lift
  have eq : CurrentRoom.scaleValue (C := C) (sign := sign) (band := j)
      r.representative j =ᶠ[𝓝 x] s.scaleValue j := same.mono fun _ hy => hy j
  refine ⟨⟨s,hs,tag⟩,?_⟩
  filter_upwards [Transfers.jet_germ eq [slot]] with y hy
  exact congrArg Neg.neg hy

end BandAgreement

namespace HasTerms

theorem band_background (C : PacketCore T F n b) (sign : Bool) (j i : Fin m) :
    HasTerms C sign j.castSucc (C.background sign j i) :=
  ⟨[], fun _ _ _ h _ => (h j rfl i).1⟩

theorem scale (C : PacketCore T F n b) (sign : Bool) (j i : Fin m) :
    HasTerms C sign j.castSucc (bandScale C sign j i) :=
  ⟨[], fun _ _ _ h _ => h.scale i⟩

theorem monomial (C : PacketCore T F n b) (sign : Bool) (j : Fin m) (γ : Space m) :
    HasTerms C sign j.castSucc (bandMonomial C sign j γ) :=
  ⟨[], fun _ _ _ h _ => h.monomial γ⟩

theorem owning (C : PacketCore T F n b) (sign : Bool) (j : Fin m)
    (slot : ComplexDerivativeSlot (n+k)) :
    HasTerms C sign j.castSucc (owningDerivativeFunction C sign j slot) :=
  ⟨[], fun _ _ _ h _ => h.owning slot⟩

#print axioms scale
#print axioms monomial
#print axioms owning

end HasTerms
end Hilbert16.CleanRoom.Calculation
